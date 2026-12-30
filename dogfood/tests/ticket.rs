//! The text of a ticket, which is a published format.
#![cfg(feature = "alloc")]

use dogfood::Ticket;
use dogfood::service::{TicketError, replay};
use proptest::prelude::*;

type Row = (u32, u32, u32);

fn rows(ticket: &Ticket) -> Vec<Row> {
    let marks = ticket.marks().iter();
    marks
        .map(|mark| (mark.at(), mark.way(), mark.ways()))
        .collect()
}

#[test]
fn the_text_of_a_ticket_is_golden() {
    for (text, marks) in [
        ("dogfood1:", vec![]),
        ("dogfood1:0.1/2#00000000", vec![(0, 1, 2)]),
        (
            "dogfood1:137.2/4,140.1/2#9f3c01ab",
            vec![(137, 2, 4), (140, 1, 2)],
        ),
        (
            "dogfood1:4294967295.4294967294/4294967295#ffffffff",
            vec![(u32::MAX, u32::MAX - 1, u32::MAX)],
        ),
    ] {
        let ticket: Ticket = text.parse().unwrap();
        assert_eq!((rows(&ticket), ticket.to_string().as_str()), (marks, text));
    }
}

#[test]
fn hostile_text_is_refused_with_its_reason() {
    use TicketError::{Header, Mark, Seal};
    for text in [
        "",
        "dogfood1",
        "dogfood2:",
        "Dogfood1:",
        " dogfood1:",
        "0.1/2",
    ] {
        assert_eq!(text.parse::<Ticket>(), Err(Header), "{text}");
    }
    for (list, error) in [
        (",", Mark { index: 0 }),
        (" ", Mark { index: 0 }),
        ("1.1/2,", Mark { index: 1 }),
        (",1.1/2", Mark { index: 0 }),
        ("1.1/2,,2.1/2", Mark { index: 1 }),
        ("1.1", Mark { index: 0 }),
        ("1/2", Mark { index: 0 }),
        ("./", Mark { index: 0 }),
        ("1.1/2 ", Mark { index: 0 }),
        ("1.1/2\n", Mark { index: 0 }),
        ("1.1/2/3", Mark { index: 0 }),
        ("1.1.1/2", Mark { index: 0 }),
        ("+1.1/2", Mark { index: 0 }),
        ("-1.1/2", Mark { index: 0 }),
        ("01.1/2", Mark { index: 0 }),
        ("00.1/2", Mark { index: 0 }),
        ("1.01/2", Mark { index: 0 }),
        ("1.1/+2", Mark { index: 0 }),
        ("1.1/0x2", Mark { index: 0 }),
        ("\u{661}.1/2", Mark { index: 0 }),
        ("4294967296.1/2", Mark { index: 0 }),
        ("1.1/4294967296", Mark { index: 0 }),
        ("1.0/2", Mark { index: 0 }),
        ("1.2/2", Mark { index: 0 }),
        ("1.1/2,2.1/0", Mark { index: 1 }),
        ("1.1/2,1.1/2", Mark { index: 1 }),
        ("1.1/2,3.1/2,2.1/2", Mark { index: 2 }),
    ] {
        let text = format!("dogfood1:{list}#9f3c01ab");
        assert_eq!(text.parse::<Ticket>(), Err(error), "{text}");
    }
    for end in [
        "",
        "#",
        "9f3c01ab",
        "#9f3c01a",
        "#9f3c01ab0",
        "#9F3C01AB",
        "#+f3c01ab",
        "#0x3c01ab",
        "#9f3c01ag",
        "##9f3c01ab",
        "#9f3c01ab#",
        "#9f3c01ab ",
        " #9f3c01a",
        "#9f3c01ab,2.1/2",
        "#\u{661}\u{661}\u{661}\u{661}",
    ] {
        let text = format!("dogfood1:1.1/2{end}");
        assert_eq!(text.parse::<Ticket>(), Err(Seal), "{text}");
    }
    // The clean ticket has no steps to seal.
    assert_eq!(
        "dogfood1:#00000000".parse::<Ticket>(),
        Err(Mark { index: 0 })
    );
    // The reading stops at the first fault, however much follows.
    let long = format!("dogfood1:{}#9f3c01ab", "1.1/2,".repeat(1 << 20));
    assert_eq!(long.parse::<Ticket>(), Err(Mark { index: 1 }));
}

/// A well-formed lie about four thousand million steps costs nothing.
#[test]
fn a_mark_beyond_every_run_is_a_drift() {
    let lie: Ticket = "dogfood1:4294967295.1/2#9f3c01ab".parse().unwrap();
    let failure = replay(&lie, |s| s.fault(1).map_or(Ok(()), Err)).unwrap_err();
    assert_eq!(
        failure.to_string(),
        "mark 4294967295.1/2 did not land on its own step"
    );
}

fn marks() -> impl Strategy<Value = Vec<Row>> {
    let row = (1..1000u32, 1..=u32::MAX - 1, any::<u32>());
    prop::collection::vec(row, 0..40).prop_map(|rows| {
        let mut at = 0;
        let row = |(gap, way, more): Row| {
            at += gap;
            (at - 1, way, way.saturating_add(more % 1000).max(way + 1))
        };
        rows.into_iter().map(row).collect()
    })
}

fn text_of(rows: &[Row], seal: u32) -> String {
    let marks = rows
        .iter()
        .map(|(at, way, ways)| format!("{at}.{way}/{ways}"));
    let seal = if rows.is_empty() {
        String::new()
    } else {
        format!("#{seal:08x}")
    };
    format!("dogfood1:{}{seal}", marks.collect::<Vec<_>>().join(","))
}

proptest! {
    #[test]
    fn a_ticket_round_trips(marks in marks(), seal: u32) {
        let text = text_of(&marks, seal);
        let ticket: Ticket = text.parse().unwrap();
        prop_assert_eq!(rows(&ticket), marks);
        prop_assert_eq!(ticket.to_string(), text);
    }

    /// One change of a good text is refused, or is the one text of another ticket.
    #[test]
    fn a_ticket_has_one_text(marks in marks(), seal: u32, place: prop::sample::Index, by in "[0-9+. /,:#a-fA]{0,3}", cut in 0..3usize) {
        let good = text_of(&marks, seal);
        let mut text = good.clone();
        let from = place.index(text.len() + 1);
        text.replace_range(from..(from + cut).min(text.len()), &by);
        if let Ok(ticket) = text.parse::<Ticket>() {
            prop_assert_eq!(&ticket.to_string(), &text);
            prop_assert_eq!(ticket == good.parse().unwrap(), text == good);
        }
    }

    #[test]
    fn any_text_is_refused_or_is_the_one(
        list in "([0-9]{1,2}[./,]){0,12}|[0-9./,#]{0,12}|\\PC{0,20}",
        seal in "(#[0-9a-f]{8})?",
    ) {
        let text = format!("dogfood1:{list}{seal}");
        if let Ok(ticket) = text.parse::<Ticket>() {
            prop_assert_eq!(ticket.to_string(), text);
            prop_assert!(ticket.marks().iter().all(|mark| 1 <= mark.way() && mark.way() < mark.ways()));
            prop_assert!(ticket.marks().is_sorted_by(|a, b| a.at() < b.at()));
        }
    }
}
