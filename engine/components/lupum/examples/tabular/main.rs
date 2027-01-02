//! A private vertical example. Only the host chooses the operation and authority.

mod component;

use component::{NAME, Tabular};
use lupum::{
    CancelSignal, HostPolicy, PendingSettlement, Receipt,
    viewport::{Action, ViewRequest},
};
use lupum::{Capability, CapabilitySet, Limits, Rollout};
use lupum::{Operation, PolicyGrant, PrincipalId, ToolPolicy, WolfgangConfig};

fn session() -> Rollout<Tabular> {
    let max_bytes = Tabular::manifest().unwrap().limits().bytes();
    let mut grant = PolicyGrant::deny_all(PrincipalId::new("example").unwrap());
    grant.capabilities =
        CapabilitySet::from_slice(&[Capability::ToolInvoke, Capability::DomainPlugin]);
    grant.tool_policy = ToolPolicy::allow_only([NAME], max_bytes).unwrap();
    let config = WolfgangConfig {
        max_scan_bytes: max_bytes,
        ..WolfgangConfig::strict_preset()
    };
    let policy = HostPolicy::new(grant, config).unwrap();
    let limits = Limits::new(12, 1_500_000, max_bytes).unwrap();
    component::interactive(&policy, limits)
}

fn publish(step: PendingSettlement<'_, Tabular>) -> &Receipt {
    step.stage_presentation(&ViewRequest::default(), &mut 2, CancelSignal::NEVER)
        .unwrap()
        .commit()
        .unwrap()
}

fn main() {
    let mut table = session();
    let result = publish(
        table
            .prepare(r#"{"csv":"city,units\nUlm,3\nRoma,"}"#)
            .unwrap(),
    );
    let revision = result.revision().clone();
    println!("{}", result.json());
    println!(
        "{}",
        publish(table.interact(&revision, 0, Action::Choice(1)).unwrap()).json()
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use component::{Error, MAX_BYTES, MAX_ROWS};
    use lupum::{
        RolloutError,
        viewport::{RenderLayer, SeriesData, SeriesStyle, ViewportControl},
    };
    use proptest::prelude::*;

    #[test]
    fn a_static_table_cannot_attest_a_slice() {
        let mut table = session();
        let mut view = ViewRequest::default();
        view.slice = Some((lupum::viewport::SliceAxis::X, 0));
        let pending = table.prepare(&request("a,b\n1,2")).unwrap();
        assert!(matches!(
            pending.stage_presentation(&view, &mut 2, CancelSignal::NEVER),
            Err(RolloutError::Compute(Error::Scene(
                lupum::viewport::SceneError::Unsupported
            )))
        ));
        assert!(table.receipt().is_none());
    }

    fn occupancy(table: &Rollout<Tabular>) -> &[f32] {
        let frame = table.displayed().unwrap().frame();
        let [RenderLayer::Series1D(series)] = frame.layers.as_ref() else {
            panic!("missing occupancy")
        };
        assert_eq!(series.name.as_ref(), "Present / missing");
        assert_eq!(series.style, SeriesStyle::Bars);
        let SeriesData::Samples(samples) = &series.data else {
            panic!("expected counts")
        };
        samples
    }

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
        let first = publish(table.prepare(&request(&csv)).unwrap());
        assert_eq!(
            first.json(),
            r#"{"column":0,"columns":257144,"rows":5000,"present":5000,"missing":0}"#
        );
        let revision = first.revision().clone();
        let last = publish(
            table
                .interact(&revision, 0, Action::Choice(columns as u32 - 1))
                .unwrap(),
        );
        assert_eq!(
            last.json(),
            r#"{"column":257143,"columns":257144,"rows":5000,"present":0,"missing":5000}"#
        );
    }

    #[test]
    fn no_anonymized_value_or_header_in_result_or_scene() {
        let csv = "\u{feff}\"private,label\",region\r\n48151623,Ulm\r\n\"10815\"\"421\",Roma\r\n48151623,";
        let mut table = session();
        let result = publish(table.prepare(&request(csv)).unwrap());
        assert_eq!(
            result.json(),
            r#"{"column":0,"columns":2,"rows":3,"present":3,"missing":0}"#
        );
        let revision = result.revision().clone();
        let pending = table.prepare(&request("other\nx")).unwrap();
        drop(pending);
        assert!(matches!(
            table.interact(&revision, 0, Action::Choice(2)),
            Err(RolloutError::Control)
        ));
        let result = publish(table.interact(&revision, 0, Action::Choice(1)).unwrap());
        assert_eq!(
            result.json(),
            r#"{"column":1,"columns":2,"rows":3,"present":2,"missing":1}"#
        );
        assert_eq!(occupancy(&table), &[2.0, 1.0]);
        let scene = table.displayed().unwrap();
        assert!(
            matches!(&*scene.frame().controls, [ViewportControl::Choice {name, options:2, selected:1}] if &**name == "Column")
        );
        assert_eq!(
            scene.labels().collect::<Vec<_>>(),
            ["Present / missing", "1", "1", "Column"]
        );
        let committed = table
            .present(&ViewRequest::default(), &mut 2, CancelSignal::NEVER)
            .unwrap();
        assert_eq!(scene, &committed);
    }

    #[test]
    fn redaction_spanning_csv_records_cannot_merge_rows() {
        let mut table = session();
        let first = publish(table.prepare(&request("a,b\n1,2\n3,")).unwrap());
        let revision = first.revision().clone();
        let previous = first.json().to_owned();
        let bars = occupancy(&table).to_vec();
        let csv =
            "key,city\n\"-----BEGIN PRIVATE KEY-----\",Ulm\n\"-----END PRIVATE KEY-----\",Roma";
        assert!(matches!(
            table.prepare(&request(csv)),
            Err(RolloutError::RedactedInput)
        ));
        assert_eq!(table.receipt().unwrap().revision(), &revision);
        assert_eq!(table.receipt().unwrap().json(), previous);
        assert_eq!(occupancy(&table), bars);
        let selected = publish(table.interact(&revision, 0, Action::Choice(1)).unwrap());
        assert_eq!(
            selected.json(),
            r#"{"column":1,"columns":2,"rows":2,"present":1,"missing":1}"#
        );
    }

    #[test]
    fn malformed_or_oversized_input_never_replaces_counts() {
        let mut table = session();
        let revision = publish(table.prepare(&request("a,b\n1,2")).unwrap())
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
        assert!(table.interact(&revision, 0, Action::Choice(1)).is_ok());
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
            let rev = publish(table.prepare(&request(&csv)).unwrap()).revision().clone();
            publish(table.interact(&rev, 0, Action::Choice(1)).unwrap());
            prop_assert_eq!(occupancy(&table), &[present as f32, (rows.len()-present) as f32]);
        }
    }
}
