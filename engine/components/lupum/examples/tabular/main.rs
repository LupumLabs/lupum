//! A private vertical example. Only the host chooses the operation and authority.

mod component;

use component::{NAME, Tabular};
use lupum::beowulf::PolicyEnforcer;
use lupum::wolves::{MAX_SCAN_BYTES, PolicyGrant, PrincipalId, ToolPolicy, WolfgangConfig};
use lupum::{Capability, CapabilitySet, Limits, Rollout};

fn session() -> Rollout<Tabular> {
    let mut grant = PolicyGrant::deny_all(PrincipalId::new("example").unwrap());
    grant.capabilities =
        CapabilitySet::from_slice(&[Capability::ToolInvoke, Capability::DomainPlugin]);
    grant.tool_policy = ToolPolicy::allow_only([NAME], MAX_SCAN_BYTES).unwrap();
    let config = WolfgangConfig {
        max_scan_bytes: MAX_SCAN_BYTES,
        ..WolfgangConfig::strict_preset()
    };
    let policy = PolicyEnforcer::new(grant, config).unwrap();
    let limits = Limits::new(12, 1_500_000, MAX_SCAN_BYTES).unwrap();
    Rollout::trusted_native(NAME, None, &policy, limits).unwrap()
}

fn main() {
    let mut table = session();
    let result = table
        .prepare(r#"{"csv":"city,units\nUlm,3\nRoma,"}"#)
        .unwrap()
        .commit();
    let revision = result.revision().clone();
    println!("{}", result.json());
    println!("{}", table.select(&revision, 0, 1).unwrap().commit().json());
}

#[cfg(test)]
mod tests {
    use super::*;
    use component::{Error, MAX_BYTES, MAX_ROWS};
    use lupum::{
        RolloutError,
        view::{Layer, Plot},
    };
    use proptest::prelude::*;

    fn request(csv: &str) -> String {
        serde_json::json!({"csv": csv}).to_string()
    }

    #[test]
    fn sparse_csv_never_materializes_thirty_gigabytes_of_padding() {
        let rows = usize::from(MAX_ROWS);
        let columns = (MAX_BYTES - 2 * rows) / 2;
        let csv = "a,".repeat(columns - 1) + "b\n" + &"1\n".repeat(rows);
        assert_eq!(csv.len(), MAX_BYTES);
        let mut table = session();
        let first = table.prepare(&request(&csv)).unwrap().commit();
        assert_eq!(
            first.json(),
            r#"{"column":0,"columns":257144,"rows":5000,"present":5000,"missing":0}"#
        );
        let revision = first.revision().clone();
        let last = table
            .select(&revision, 0, columns as u32 - 1)
            .unwrap()
            .commit();
        assert_eq!(
            last.json(),
            r#"{"column":257143,"columns":257144,"rows":5000,"present":0,"missing":5000}"#
        );
    }

    #[test]
    fn no_anonymized_value_or_header_in_result_or_scene() {
        let csv = "\u{feff}\"private,label\",region\r\n48151623,Ulm\r\n\"10815\"\"421\",Roma\r\n48151623,";
        let mut table = session();
        let result = table.prepare(&request(csv)).unwrap().commit();
        assert_eq!(
            result.json(),
            r#"{"column":0,"columns":2,"rows":3,"present":3,"missing":0}"#
        );
        let revision = result.revision().clone();
        let pending = table.prepare(&request("other\nx")).unwrap();
        drop(pending);
        assert!(matches!(
            table.select(&revision, 0, 2),
            Err(RolloutError::Control)
        ));
        let result = table.select(&revision, 0, 1).unwrap().commit();
        assert_eq!(
            result.json(),
            r#"{"column":1,"columns":2,"rows":3,"present":2,"missing":1}"#
        );
        assert_eq!(
            table.scene().layers(),
            &[
                Layer::Metric("Matched rows", 3.0),
                Layer::Plot("Present / missing", Plot::Bars, vec![2.0, 1.0]),
            ]
        );
        let control = table.scene().controls()[0];
        assert_eq!(
            (control.label, control.options, control.selected),
            ("Column", 2, 1)
        );
    }

    #[test]
    fn redaction_spanning_csv_records_cannot_merge_rows() {
        let mut table = session();
        let first = table.prepare(&request("a,b\n1,2\n3,")).unwrap().commit();
        let revision = first.revision().clone();
        let previous = first.json().to_owned();
        let layers = table.scene().layers().to_vec();
        let csv =
            "key,city\n\"-----BEGIN PRIVATE KEY-----\",Ulm\n\"-----END PRIVATE KEY-----\",Roma";
        assert!(matches!(
            table.prepare(&request(csv)),
            Err(RolloutError::RedactedInput)
        ));
        assert_eq!(table.receipt().unwrap().revision(), &revision);
        assert_eq!(table.receipt().unwrap().json(), previous);
        assert_eq!(table.scene().layers(), layers);
        let selected = table.select(&revision, 0, 1).unwrap().commit();
        assert_eq!(
            selected.json(),
            r#"{"column":1,"columns":2,"rows":2,"present":1,"missing":1}"#
        );
    }

    #[test]
    fn malformed_or_oversized_input_never_replaces_counts() {
        let mut table = session();
        let revision = table
            .prepare(&request("a,b\n1,2"))
            .unwrap()
            .commit()
            .revision()
            .clone();
        for bad in [
            "\nx",
            "a\rx\n1",
            "a\n\"bad",
            "a\nx\"y",
            "x\n\"1\"x",
            "a\nx,y",
            "a\n\"x\ny\"",
        ] {
            assert!(matches!(
                table.prepare(&request(bad)),
                Err(RolloutError::Compute(_))
            ));
        }
        let wide = "x".repeat(MAX_BYTES + 1);
        assert!(matches!(
            table.prepare(&request(&wide)),
            Err(RolloutError::Compute(Error::Size))
        ));
        let tall = "id\n".to_owned() + &"x\n".repeat(usize::from(MAX_ROWS) + 1);
        assert!(matches!(
            table.prepare(&request(&tall)),
            Err(RolloutError::Compute(Error::Rows))
        ));
        assert_eq!(table.receipt().unwrap().revision(), &revision);
        assert!(table.select(&revision, 0, 1).is_ok());
    }

    proptest! {
        #[test]
        fn quoted_occupancy_agrees_with_source_rows(
            rows in prop::collection::vec("[ ab,Ω\"]{0,20}", 0..48)
        ) {
            let mut csv = String::from("a,b\n");
            let mut present = 0;
            for value in &rows {
                csv.push_str(&format!("x,\"{}\"\n", value.replace('"', "\"\"")));
                present += usize::from(!value.trim().is_empty());
            }
            let mut table = session();
            let rev = table.prepare(&request(&csv)).unwrap().commit().revision().clone();
            table.select(&rev, 0, 1).unwrap().commit();
            prop_assert_eq!(&table.scene().layers()[1],
                &Layer::Plot("Present / missing", Plot::Bars, vec![present as f64, (rows.len()-present) as f64]));
        }
    }
}
