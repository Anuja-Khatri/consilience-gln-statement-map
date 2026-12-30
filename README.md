# What do the 29 Langlands theorems in constantterm/gln actually state? A full statement map

In December 2026 an anonymous account published constantterm/gln, a Lean library that claims proofs of Langlands reciprocity for GL_n over number fields, Ramanujan and Selberg, the grand Riemann hypothesis and other results. Lean and the MIT checks settle whether the proofs are correct. They do not settle whether each statement means what its name says, because the statements use definitions written inside the repository.

This repository maps, for each of the 29 headline theorems, the repository-defined declarations its statement rests on, so that experts know which definitions to read first. It rules on nothing.

## Results at a glance

- The 29 headlines rest on 3,416 declarations defined in `Challenge.lean` (of 5,202 non-headline declarations there). Per headline: 5 to 1,361.
- Five headlines restate others: they are the five `type_of%` conjunctions (`ramanujan`, `riemannForMotives`, `automorphyOfMotives`, `grandRiemann`, `eigenvalueOneQuarter`).
- Five questions for the author and for experts, listed below.

## What held up

- No definition is trivially true or constant in its parameters; none of the 733 structures and classes is empty.
- All 516 `sorry` are comparator stubs (429 theorem statements, 87 instances of Prop-valued classes). No data in any statement is left for the solution to fill.
- No `axiom`, `opaque`, `unsafe`, `partial`, `implemented_by`, `extern`, `native_decide` or option that switches off Lean's final type check in `Challenge.lean`.
- No signature in the statement layer has a name that `autoImplicit` would silently bind (115 sections turn it on).
- Every README claim and alphaXiv entry maps one to one onto the 29 declarations.
- The Riemann clause of `riemann_hypothesis_standard_and_pairs` is Mathlib's own `_root_.RiemannHypothesis`.

## Questions

1. `hasse_weil_smooth_proper`: the automorphic clause ranges over smooth projective varieties (`IsVariety`, line 9620); the smooth proper case enters through `Proper.GoodReduction` (line 26765) with Betti numbers and an L-function outside bad places. Is automorphy meant for smooth proper varieties that are not projective?
2. `LocalCorrespondence.IsLocalLanglandsData` guards 15 clauses in 12 headlines; existence of such data is asserted only in `LocalCorrespondence.LLC`, a clause of `words`. The other 11 guarded headlines are non-vacuous only together with `words`.
3. 52 statement-layer definitions are `Classical.epsilon` values; for which is a witness guaranteed at every use? (One, `toGL`, is already known not to be: issue #137.)
4. A global, high-priority instance (`SymplecticTransfer.glMeas`, line 78) makes `borel` the measurable structure on every `GL ι A`, replacing Mathlib's default. Intended everywhere, including over the adeles?
5. `Cover.Compl` (line 29052) is an arbitrary element of a nonempty type; do the statements using it depend only on what its fields fix?

Reading notes: 397 bare names in the statement layer resolve to a repository definition that hides a Mathlib root name of the same spelling; 916 `attribute [-instance]` lines change which instances each section sees; two notations are declared with `hygiene false`.

## Files

| File | What it holds |
|---|---|
| `statement_map.csv`, `statement_map.md` | One row per headline: alphaXiv number and title, Lean name and line, what it restates, repo names in the statement, declarations reached, clauses under `IsLocalLanglandsData`, Mathlib names in the statement |
| `headline_dependencies.csv` | Every (headline, declaration) pair, with kind and line in `Challenge.lean` |
| `questions.md` | The five questions with line references |
| `local_langlands_guards.csv` | Per headline: clauses under `IsLocalLanglandsData`, and whether it reaches `LocalCorrespondence.LLC`, the one place existence is asserted |
| `choice_definitions.csv` | All 104 statement-layer definitions built with a choice operator (52 `Classical.epsilon`, 49 `choose`, 3 others), with line and the expression |
| `epsilon_values.csv` | The 52 `Classical.epsilon` definitions alone, with lines |
| `name_shadowing.csv` | All 650 statement-layer uses of a name Mathlib also has: 397 where the repo definition hides Mathlib's, 253 where the type settles it |
| `global_instances.csv` | The 83 global instances whose class and type come entirely from Mathlib or Lean, so they change how Mathlib objects behave (`glMeas` is one), with priority and whether the body is a `sorry` |
| `erased_instances.csv` | The 42 instances erased by the 916 `attribute [-instance]` lines, with counts |
| `notations.csv` | The 26 notations, with scope, expansion and the two declared with `hygiene false` |
| `set_options.csv` | Every `set_option` in the file, with counts |
| `claims_to_declarations.csv` | Every README claim and alphaXiv entry, with the declarations it maps to |
| `sorry_instances.csv` | The 87 instances left as `sorry` for the solution, with class and whether it is Prop-valued |
| `declaration_inventory.csv` | Commands in `Challenge.lean` by kind |
| `mathlib_standins.csv`, `mathlib_standins.md` | Where the repository defines its own version of a concept Mathlib already has (number fields, adeles, Galois groups, L-functions and more), with lines |

## Source

constantterm/gln at commit `9924a353b78b2920c20fdf585ae0e302d6206451`; `Challenge.lean` sha256 `7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d` (identical to the file at `2e2c0bfdd88e`, which the MIT checks used). Mathlib at `d13f23b723b8`. The files were read as text; nothing from the repository was built or run. No file from the repository is copied here.

## Credit

Andrew V. Sutherland's checks (math.mit.edu/~drew/gln); issue #179 (LostInIntrospection); mathadoor-labs/gln-independent-audit (Kasım Emre Aksoy); issues #118, #137, #155, #186, #107, #167, #181, #4, #140; the gln atlas (#206). Points first raised there are credited where they appear.

This work was AI-assisted and checked by Anuja Khatri.
