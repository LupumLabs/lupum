//! Rendering of a ledger as a short text, for a person or a model to read.

use alloc::{boxed::Box, format, string::String, vec::Vec};

use super::StackLedger;
use crate::date::CalendarDate;

/// Maximum length in bytes of a brief.
pub const MAX_BRIEF_BYTES: usize = 4096;

/// Heading, and `count` lines that are formatted when they are asked for.
struct Section<'a> {
    heading: String,
    count: usize,
    line: Box<dyn Fn(usize) -> String + 'a>,
}

impl Section<'_> {
    fn left_out(&self, shown: usize) -> String {
        format!("- and {} more\n", self.count - shown)
    }

    /// Bytes that this section still needs after the first `shown` lines: the others, or the line
    /// that counts them if that is shorter.
    fn least_after(&self, shown: usize) -> usize {
        let most = self.left_out(shown).len();
        let mut bytes = 0;
        // A line has some bytes, so this stops after a few.
        for index in shown..self.count {
            bytes += (self.line)(index).len();
            if bytes >= most {
                return most;
            }
        }
        bytes
    }
}

/// Renders `ledger` on the day `today` as ASCII lines, at most [`MAX_BRIEF_BYTES`] in all.
///
/// The findings come first, then the exceptions in force by last day, the owners, and the packages.
/// Every section states its full count. Nothing is left out if everything fits. Otherwise the
/// earlier sections get the room, and one that does not fit ends with the number of lines left out.
/// No line is cut.
///
/// Equal ledgers give equal bytes, so to verify a brief, render it again and compare.
pub fn render_brief(ledger: &StackLedger, today: CalendarDate) -> String {
    let findings = ledger.audit(today);
    let mut in_force: Vec<_> = ledger
        .exceptions()
        .iter()
        .filter(|entry| entry.window().contains(today))
        .collect();
    in_force.sort_by_key(|entry| entry.window().last());
    let not = ledger.exceptions().len() - in_force.len();
    let (owners, packages) = (ledger.ownership(), ledger.packages());

    let sections = [
        Section {
            heading: format!("findings: {}\n", findings.len()),
            count: findings.len(),
            line: Box::new(|index| format!("- {}\n", findings[index])),
        },
        Section {
            heading: format!("exceptions: {} in force, {not} not\n", in_force.len()),
            count: in_force.len(),
            line: Box::new(|index| {
                let entry = in_force[index];
                let (subject, last) = (entry.subject(), entry.window().last());
                let approver = entry.approver().as_str();
                format!("- {subject} until {last} by {approver}\n")
            }),
        },
        Section {
            heading: format!("owners: {}\n", owners.len()),
            count: owners.len(),
            line: Box::new(|index| {
                format!("- {}: {}\n", owners[index].domain(), owners[index].owner())
            }),
        },
        Section {
            heading: format!("packages: {}\n", packages.len()),
            count: packages.len(),
            line: Box::new(|index| {
                let entry = &packages[index];
                let (license, count) = (entry.license().as_str(), entry.dependencies().len());
                format!("- {}: {license}, dependencies: {count}\n", entry.name())
            }),
        },
    ];

    let mut brief = format!("stack on {today}\n");
    let mut reserved: usize = sections
        .iter()
        .map(|section| section.heading.len() + section.least_after(0))
        .sum();
    for section in &sections {
        reserved -= section.heading.len() + section.least_after(0);
        brief.push_str(&section.heading);
        let mut shown = 0;
        while shown < section.count {
            let line = (section.line)(shown);
            let least = line.len() + section.least_after(shown + 1) + reserved;
            if brief.len() + least > MAX_BRIEF_BYTES {
                // There is room for this, because it was part of the least until now.
                brief.push_str(&section.left_out(shown));
                break;
            }
            brief.push_str(&line);
            shown += 1;
        }
    }
    brief
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;
    use crate::{
        capability::PrincipalId,
        date::DateWindow,
        stack::{
            CapabilityDomain, ExceptionEntry, ExceptionSubject, LicenseClass, MAX_DOMAIN_BYTES,
            MAX_EXCEPTIONS, MAX_OWNERS, MAX_PACKAGE_NAME_BYTES, MAX_PACKAGES, OwnershipEntry,
            PackageEntry, PackageName,
            tests::{arb_raw, ledger, troubled},
        },
    };

    fn day(day: u8) -> CalendarDate {
        CalendarDate::new(2026, 6, day).unwrap()
    }

    /// Compares the brief with every line that it could have, and returns how many it left out.
    fn check(ledger: &StackLedger, today: CalendarDate) -> usize {
        let findings = ledger.audit(today);
        let mut in_force: Vec<_> = ledger.exceptions().iter().collect();
        in_force.retain(|entry| entry.window().contains(today));
        in_force.sort_by_key(|entry| entry.window().last());
        let not = ledger.exceptions().len() - in_force.len();
        let exceptions = in_force.iter().map(|entry| {
            let (subject, last) = (entry.subject(), entry.window().last());
            format!(
                "- {subject} until {last} by {}\n",
                entry.approver().as_str()
            )
        });
        let owners = ledger.ownership().iter();
        let packages = ledger.packages().iter().map(|entry| {
            let (license, count) = (entry.license().as_str(), entry.dependencies().len());
            format!("- {}: {license}, dependencies: {count}\n", entry.name())
        });
        let sections: [(String, Vec<String>); 4] = [
            (
                format!("findings: {}\n", findings.len()),
                findings.iter().map(|f| format!("- {f}\n")).collect(),
            ),
            (
                format!("exceptions: {} in force, {not} not\n", in_force.len()),
                exceptions.collect(),
            ),
            (
                format!("owners: {}\n", ledger.ownership().len()),
                owners
                    .map(|entry| format!("- {}: {}\n", entry.domain(), entry.owner()))
                    .collect(),
            ),
            (
                format!("packages: {}\n", ledger.packages().len()),
                packages.collect(),
            ),
        ];

        let brief = render_brief(ledger, today);
        assert!(brief.len() <= MAX_BRIEF_BYTES, "{}", brief.len());
        let printable = |b| b == b'\n' || (b' '..=b'~').contains(&b);
        assert!(brief.bytes().all(printable));

        let title = format!("stack on {today}\n");
        let mut rest = brief.strip_prefix(&title).unwrap();
        let (mut whole, mut left_out) = (title.len(), 0);
        for (heading, lines) in &sections {
            whole += heading.len() + lines.iter().map(String::len).sum::<usize>();
            rest = rest.strip_prefix(heading).unwrap();
            let mut left = &lines[..];
            while let Some((line, others)) = left.split_first()
                && let Some(after) = rest.strip_prefix(line)
            {
                (rest, left) = (after, others);
            }
            if !left.is_empty() {
                let more = format!("- and {} more\n", left.len());
                rest = rest.strip_prefix(&more).unwrap();
                left_out += left.len();
            }
        }
        assert_eq!(rest, "");
        // It leaves something out exactly when it has to.
        assert_eq!(left_out > 0, whole > MAX_BRIEF_BYTES, "{whole}");
        left_out
    }

    #[test]
    fn a_brief_puts_what_is_broken_first() {
        let brief = render_brief(&troubled(), day(12));
        assert_eq!(
            brief,
            "\
stack on 2026-06-12
findings: 7
- P1 stack.contested-domain at search (2 owners)
- P1 stack.dependency-cycle at agpl (packages: 3)
- P1 stack.dependency-cycle at core (packages: 2)
- P1 stack.incompatible-license at app/gpl (permissive on strong_copyleft)
- P1 stack.undeclared-dependency at app/gone
- P1 stack.undeclared-owner at search/missing
- P2 stack.unknown-license at vendored
exceptions: 2 in force, 0 not
- ownership auth/util until 2026-06-12 by will
- license app/agpl until 2026-06-20 by will
owners: 4
- auth: core
- auth: util
- search: app
- search: missing
packages: 6
- agpl: network_copyleft, dependencies: 2
- app: permissive, dependencies: 4
- core: permissive, dependencies: 1
- gpl: strong_copyleft, dependencies: 1
- util: permissive, dependencies: 1
- vendored: unknown, dependencies: 1
"
        );
        assert_eq!(check(&troubled(), day(12)), 0);
        assert!(render_brief(&troubled(), day(13)).contains("exceptions: 1 in force, 1 not\n"));
    }

    #[test]
    fn a_brief_is_whole_up_to_the_last_byte() {
        // 25 packages with the longest names, except that the last name has `last` bytes. An owner
        // adds a line of 134 bytes.
        let ledger = |last: usize, owned: bool| {
            let name = |i: usize| {
                let len = if i == 24 {
                    last
                } else {
                    MAX_PACKAGE_NAME_BYTES
                };
                PackageName::new(format!("{:x<len$}", format!("p{i:02}"))).unwrap()
            };
            let packages =
                (0..25).map(|i| PackageEntry::new(name(i), LicenseClass::Permissive, []));
            let packages: Vec<_> = packages.map(Result::unwrap).collect();
            let owner = OwnershipEntry::new(CapabilityDomain::new("d").unwrap(), name(0));
            StackLedger::new(packages, owned.then_some(owner), []).unwrap()
        };
        let rendered = |last, owned| {
            let ledger = ledger(last, owned);
            (render_brief(&ledger, day(1)).len(), check(&ledger, day(1)))
        };
        assert_eq!(rendered(MAX_PACKAGE_NAME_BYTES, false), (4085, 0));
        assert_eq!(rendered(5, true), (MAX_BRIEF_BYTES, 0));
        let (bytes, left_out) = rendered(6, true);
        assert!(bytes < MAX_BRIEF_BYTES && left_out == 1);
    }

    #[test]
    fn a_line_that_is_shorter_than_the_count_is_shown_instead() {
        // The last owners take 9 bytes each, and the line that counts them would take 13. The other
        // names move the end of the brief over every place near the limit.
        let mut whole = 0;
        for (long, first) in (12..18).flat_map(|long| (1..=100).map(move |first| (long, first))) {
            let lengths = [first].into_iter().chain([100].repeat(long)).chain([1; 3]);
            let owners = lengths.enumerate().map(|(i, len)| {
                let domain = CapabilityDomain::new(format!("d{i:02}")).unwrap();
                OwnershipEntry::new(domain, PackageName::new("x".repeat(len)).unwrap())
            });
            let ledger = StackLedger::new([], owners, []).unwrap();
            whole += usize::from(check(&ledger, day(1)) == 0);
        }
        assert!((1..600).contains(&whole), "{whole}");
    }

    #[test]
    fn the_largest_ledger_still_fits_and_counts_what_it_left_out() {
        // Every other name is short, so that a short line often follows one that does not fit.
        let text = |i: usize, longest: usize| {
            let len = if i.is_multiple_of(2) { longest } else { 4 };
            format!("{:x<len$}", format!("p{i:03}"))
        };
        let name = |i| PackageName::new(text(i, MAX_PACKAGE_NAME_BYTES)).unwrap();
        let domain = |i| CapabilityDomain::new(text(i, MAX_DOMAIN_BYTES)).unwrap();
        let window = DateWindow::new(day(1), day(9)).unwrap();
        let approver = PrincipalId::new("w".repeat(128)).unwrap();
        for license in [LicenseClass::Permissive, LicenseClass::Unknown] {
            let packages = (0..MAX_PACKAGES).map(|i| PackageEntry::new(name(i), license, []));
            let ownership = (0..MAX_OWNERS).map(|i| OwnershipEntry::new(domain(i), name(i)));
            let exceptions = (0..MAX_EXCEPTIONS).map(|i| {
                let subject = ExceptionSubject::License {
                    dependent: name(i),
                    dependency: name(i + 1),
                };
                ExceptionEntry::new(subject, window, approver.clone())
            });
            let packages: Vec<_> = packages.map(Result::unwrap).collect();
            let ledger = StackLedger::new(packages, ownership, exceptions).unwrap();
            for today in [day(5), day(10)] {
                assert!(check(&ledger, today) > 0);
                // It uses the room it has: one more line of any kind would not have fit.
                assert!(render_brief(&ledger, today).len() > MAX_BRIEF_BYTES - 512);
            }
        }
    }

    proptest! {
        #[test]
        fn k3_a_brief_fits_and_its_counts_add_up(raw in arb_raw(), today in 1..13u8) {
            check(&ledger(&raw), day(today));
        }
    }
}
