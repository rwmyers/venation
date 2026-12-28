# The graph file, version 1

One JSON file holds the whole graph: what's in the code, and how it connects. Every scan rebuilds it.

Two things check it. `schema/graph.schema.json` checks the shape of each entry. The rules below need the whole file. `venation check` checks both, and refuses a file where one object has the same key twice.

```json
{
  "format": "venation",
  "version": 1,
  "project": "heater",
  "commit": "a1b2c3d",
  "files": [...],
  "items": [...],
  "links": [...],
  "bodies": {...}
}
```

`commit` is left out if the code isn't in Git, and ends in `-dirty` if tracked files had changes.

## Ids

An id is the language, a colon, and the item's full name: `cpp:app::Thermostat::tick(int)`. A function or method has its parameter types in it. An id never holds a line number, so it stays the same when code moves within a file. Saved views refer to ids.

If two items would get the same id, each has its file added, as in `rust:tool::Args [src/args.rs]`.

## Files

| Field | Meaning |
| --- | --- |
| `path` | Relative to the scanned folder |
| `language` | Such as `cpp` |
| `parse_errors` | How many places couldn't be read |

## Items

An item is a `class`, `field`, `method` or `function`. A struct, enum or trait is a `class` too, and `form` says what the language calls it.

| Field | On | Meaning |
| --- | --- | --- |
| `id`, `kind`, `name` | All | `name` is the last part of the full name |
| `at` | All | Every place it appears: `file`, `line`, `end` and `role`, which is `declaration` or `definition` |
| `declared_in` | Fields and methods, and a class inside a class | A class. It says nothing about what holds or points to what |
| `namespace` | All, optional | |
| `visibility` | Fields and methods, optional on the rest | `public`, `protected` or `private` |
| `form` | Classes, optional | Such as `struct` or `trait` |
| `type` | Fields, optional | |
| `params` | Methods and functions | A list of `name`, which is optional, and `type` |
| `returns` | Methods and functions, optional | A type |
| `virtual` | Methods | Another method may run instead |
| `abstract`, `static` | Methods, optional. `abstract` on functions too | |
| `doc` | All, optional | Its documentation comment as plain text. The comment marks and shared indentation are left out, but tags such as `@param` stay. If a function has one at its declaration and one at its definition, it's the declaration's |

A type is its `text` as the code has it, plus `item` if it leads to one class in the project.

## Links

| Field | Meaning |
| --- | --- |
| `kind` | `inherits`, `implements` or `uses` |
| `from` | The class or function it starts at. Only `uses` can start at a function |
| `to` | A class, or `null` if it's outside the project |
| `text` | The name in the code, if `to` is `null` |
| `via` | For `uses`: the field. A function has none, because it uses what its parameters and variables name |
| `certainty`, `why` | See below |

Calls aren't links. They're in the bodies.

## Bodies

`bodies` has the steps of each function or method, under its id. A step has `step`, `line`, and:

| `step` | Fields |
| --- | --- |
| `call` | `text`, `to` (a list of functions and methods), `certainty`, `why` |
| `if` | `condition`, `then`, and `else` if there is one |
| `loop`, `closure` | `text`, `body` |
| `switch` | `on`, `cases`: each a `label` and a `body` |
| `try` | `body`, `handlers`: each a `label` and a `body` |
| `return` | `text`, if it returns something |

## Certainty

| `certainty` | Meaning | Targets | `why` |
| --- | --- | --- | --- |
| `certain` | The full name matched one thing | Exactly 1 | |
| `guessed` | It's one of these | At least 1 | Required |
| `unknown` | Nothing in the project matched, such as a library call | 0 | |

A link has one target at most. If a name could mean several classes, each gets its own guessed link.

| `why` | Meaning |
| --- | --- |
| `virtual` | A virtual or trait method, so one in a subclass may run instead. All of those are listed |
| `several` | More than one thing has that name |
| `ending` | Only the end of the full name matched |
| `generic` | A generic type, and any type that fits may be used |

The program that shows the graph puts these into words.

## Rules

`venation check` gives the first rule that's broken, and where.

| Code | What's wrong |
| --- | --- |
| `repeated_id` | Two items have the same id |
| `declared_in_not_a_class` | An item's `declared_in` isn't a class in the file |
| `declared_in_itself` | An item's `declared_in` is the item itself. A class with a field of its own type, such as a linked list node, is fine |
| `type_not_a_class` | A type's `item` isn't a class in the file |
| `file_not_listed` | An item is in a file that `files` doesn't list |
| `source_wrong` | A link's `from` isn't in the file, or can't start that kind of link |
| `target_not_a_class` | A link's `to` isn't a class in the file |
| `via_not_a_field` | A link's `via` isn't a field in the file |
| `via_of_another_class` | A link's `via` is a field of a class other than its `from` |
| `body_without_function` | A body's id isn't a function or method in the file |
| `call_target_wrong` | A call's `to` lists something that isn't a function or method in the file |
| `certain_not_one` | `certain`, but not exactly one target |
| `guessed_without_target` | `guessed`, but no target |
| `guessed_without_reason` | `guessed`, but no `why` |
| `unknown_with_target` | `unknown`, but with a target |

## Versions

- The number goes up only when an older reader would misread the file. A new optional field doesn't raise it.
- A reader skips fields it doesn't know, and refuses a newer version.
- There's no converter, because a scan rebuilds the file.

## The older format

Canopy first wrote this format as `canopy-graph`. `declared_in` was called `owner`, and `why` was free text. Nothing reads it any more, so scan the code again. Saved views don't have to change, because they refer to ids, and those are the same.
