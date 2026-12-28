# The comparison of two graphs, version 1

`venation diff OLD.json NEW.json` prints one graph with everything that's in either of the two, and marks what isn't the same. It's made anew each time, so nothing stores it. It isn't proven, only tested. The one proven part is the rule that picks which class renames to suggest.

It has the parts of a [graph](FORMAT.md): `files`, `items`, `links` and `bodies`. Take out all that was added and you have the old graph. Take out all that was removed and you have the new one. On top of that:

| Field | Meaning |
| --- | --- |
| `format`, `version` | `venation-diff`, 1 |
| `project`, `commit` | Those of the new graph |
| `old` | `project`, `commit` and `version` of the old one |
| `renames` | The renames that were accepted, as pairs of an old and a new id |
| `suggestions` | Renames that may be right, see below |

Entries that are in both are as the new graph has them, with its line numbers. An entry that isn't the same also has:

| Field | Meaning |
| --- | --- |
| `change` | One of the words below. Without it, nothing has changed |
| `what` | Which fields changed, on items and steps |
| `was` | The old values of those fields, `null` if there was none |

A line number that shifts is no change.

## Items

| `change` | Meaning |
| --- | --- |
| `added`, `removed` | It's in one graph only |
| `changed` | Something in `what` is different |
| `targets` | Its code reads the same, but a call in it can reach something else now |
| `doc` | Only its documentation comment is different |

`what` has the item's own fields, such as `visibility` or `params`, and:

- `at`: it's in another file now. If a whole file moved, only its classes and functions say so, and their members don't.
- `body`: its steps changed.
- `targets`: its calls go elsewhere.

A class doesn't count as changed because a member did. `was` has the old `at` for each changed item, and the old `id` for each one that a rename gave another.

## Links

A link is `added`, `removed`, or `changed` if only its certainty or the reason for it is different.

## Steps

The steps of both versions are lined up. A call stays the same call if only its arguments change, and an `if`, `loop` or other block if it has the same words or half of its calls. What can't be lined up is `removed` from one place and `added` in another. If those two are the same, with the same targets, they're `moved_out` and `moved_in`.

A `changed` step has `text` in `what` if it reads differently, and `targets` if it goes elsewhere. `was` then has its old words under the field that a step has them in, or the old `to`, `certainty` and `why`, and always the old `line`. A `case` or handler can be `added`, `removed`, or `changed` if its label is different.

## Renames

A new id means that one item is gone and another is new. Nothing treats the two as the same until you say so. `suggestions` has pairs with `from`, `to` and the reason in `because`:

| `because` | Meaning |
| --- | --- |
| `members` | A class with many of the same members: `shared` of `of`. The rule is the one for saved views |
| `body` | A method of the same class, or a function, with the same steps |
| `name` | A method of the same class, or a function in the same file, with the same name and other parameters |

`body` and `name` only suggest something if there's a single choice.

To accept one, add it to the command: `venation diff old.json new.json 'cpp:Relay=>cpp:Solid'`. What's in a renamed class goes along, and so does its name in types, code and comments elsewhere, so only real changes are left. Renamed fields aren't suggested.
