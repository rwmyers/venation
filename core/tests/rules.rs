use venation_core::{check, has_id, ids_in_order, keep_places, Link, Place, Verdict};

fn link(source: u32, target: u32) -> Link {
    Link { source, target }
}

#[test]
fn ids_must_rise() {
    assert!(ids_in_order(&vec![]));
    assert!(ids_in_order(&vec![7]));
    assert!(ids_in_order(&vec![0, 3, u32::MAX]));
    assert!(!ids_in_order(&vec![3, 3]));
    assert!(!ids_in_order(&vec![1, 4, 2]));
}

#[test]
fn search_finds_exactly_what_is_there() {
    let ids: Vec<u32> = (0..50).map(|n| n * 2 + 1).collect();
    for id in 0..102 {
        assert_eq!(has_id(&ids, id), ids.contains(&id), "{id}");
    }
    assert!(!has_id(&vec![], 0));
}

#[test]
fn check_names_the_first_problem() {
    let ids = vec![1, 2, 5];
    assert!(matches!(check(&ids, &vec![link(1, 5), link(2, 2)]), Verdict::Valid));
    assert!(matches!(
        check(&ids, &vec![link(1, 5), link(1, 3), link(4, 1)]),
        Verdict::BrokenLink(1)
    ));
    assert!(matches!(
        check(&vec![2, 1], &vec![link(9, 9)]),
        Verdict::IdsNotInOrder
    ));
}

#[test]
fn places_of_gone_items_are_dropped() {
    let places = vec![
        Place { item: 5, row: 10 },
        Place { item: 3, row: 11 },
        Place { item: 1, row: 12 },
    ];
    let kept = keep_places(&vec![1, 2, 5], &places).unwrap();
    let kept: Vec<_> = kept.iter().map(|p| (p.item, p.row)).collect();
    assert_eq!(kept, [(5, 10), (1, 12)]);
    assert!(keep_places(&vec![5, 1], &places).is_none());
}
