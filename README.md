# What do the 29 Langlands theorems in constantterm/gln actually state? A full statement map

In December 2026 an anonymous account published constantterm/gln, a Lean library that claims proofs of Langlands reciprocity for GL_n over number fields, Ramanujan and Selberg, the grand Riemann hypothesis and other results. Lean and the MIT checks settle whether the proofs are correct. They do not settle whether each statement means what its name says, because the statements use definitions written inside the repository.

This repository maps, for each of the 29 headline theorems, the repository-defined declarations its statement rests on, so that experts know which definitions to read first. It rules on nothing.

## Results at a glance

- The 29 headlines rest on 3,416 declarations defined in `Challenge.lean` (of 5,202 non-headline declarations there). Per headline: 5 to 1,361.
- Five headlines restate others: they are the five `type_of%` conjunctions (`ramanujan`, `riemannForMotives`, `automorphyOfMotives`, `grandRiemann`, `eigenvalueOneQuarter`).
- Five questions, listed below with their answers. They were worked out in issue #235 with itzikgolo and mathadoor-labs, and from the repository's own proof files.

## What held up

- No definition is trivially true or constant in its parameters; none of the 733 structures and classes is empty.
- All 516 `sorry` are comparator stubs (429 theorem statements, 87 instances of Prop-valued classes). No data in any statement is left for the solution to fill.
- No `axiom`, `opaque`, `unsafe`, `partial`, `implemented_by`, `extern`, `native_decide` or option that switches off Lean's final type check in `Challenge.lean`.
- No signature in the statement layer has a name that `autoImplicit` would silently bind (115 sections turn it on).
- Every README claim and alphaXiv entry maps one to one onto the 29 declarations.
- The Riemann clause of `riemann_hypothesis_standard_and_pairs` is Mathlib's own `_root_.RiemannHypothesis`.

## Questions

1. Does `hasse_weil_smooth_proper` cover varieties that are not projective? Yes, through `Proper.GoodReduction` (line 26765, field `automorphic` at line 26688) and `Complete.GoodReduction` (line 26872). Only the clauses `Field.HasseWeilSerre` and `Projector.Result` are restricted to projective varieties.
2. Where does existence of local Langlands data live? `LocalCorrespondence.IsLocalLanglandsData` guards 15 clauses written directly in 12 theorem statements, and existence is asserted only in `LocalCorrespondence.LLC`, a clause of `words`. Only `galois_to_automorphic` sits entirely under the guard, so it is the one to cite together with `words`.
3. Do the 55 definitions built on `Classical.epsilon` have a witness where they are used? mathadoor-labs went through all 55 and left four that `Challenge.lean` alone does not settle: `average`, `oneInt`, `frob` and `frame`. The repository proves what is needed for each of them. File and line are in `questions.md`. The frame that `GalRep.frame` picks is not unique, and the choice does not matter for `shtukas_definition`: [`frame_independence/`](frame_independence/) proves it in Lean at all five places where the frame reaches the statement.
4. Does `SymplecticTransfer.glMeas` (line 78), which replaces Mathlib's measurable structure on `GL ι A` with `borel`, change anything? No. The two agree over local fields and over the adeles.
5. Does the arbitrary completion in `Cover.Compl` (line 29052) matter? No. It is unique up to a rank-preserving order isomorphism (itzikgolo, issue #235), and its only headline use (`red_eq`, line 29260) does not see the difference.

Reading notes: `Challenge.lean` has 0 comments and 0 docstrings in 37,779 lines, so the names are the only description of what each definition means; 397 uses of a bare name in the statement layer resolve to a repository definition that hides a Mathlib root name of the same spelling; 916 `attribute [-instance]` lines change which instances each section sees; two notations are declared with `hygiene false`, used only at lines 18112 and 18114, where they mean what is intended.

## Limits of this map

The map is a reading of the text. It follows names, so it misses some uses through dot notation, for example `ShtukaTheory.complete` and `ShtukaTheory.GalRep.frame`, and it does not follow type class instances. Treat every count of declarations reached as approximate. The compiled cones in issues #179 and #236 are the source for exact counts.

## Files

| File | What it holds |
|---|---|
| `statement_map.csv`, `statement_map.md` | One row per headline: alphaXiv number and title, Lean name and line, what it restates, repo names in the statement, declarations reached, clauses under `IsLocalLanglandsData`, Mathlib names in the statement |
| `headline_dependencies.csv` | Every (headline, declaration) pair, with kind and line in `Challenge.lean` |
| `questions.md` | The five questions with line references, and the answer to each |
| `frame_independence/` | Two Lean files proving that `shtukas_definition` does not depend on which frame `GalRep.frame` picks, with `BUILD.md` (commands, versions, checks, times) and the build log |
| `local_langlands_guards.csv` | Per headline: clauses under `IsLocalLanglandsData` written in the theorem statement (guards inside definitions, such as `Complete.Result`, are not counted), and whether it reaches `LocalCorrespondence.LLC`, the one place existence is asserted |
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

constantterm/gln at commit `9924a353b78b2920c20fdf585ae0e302d6206451`; `Challenge.lean` sha256 `7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d` (identical to the file at `2e2c0bfdd88e`, which the MIT checks used). Mathlib at `d13f23b723b8`. The statement map comes from reading the files as text. The proofs in `frame_independence/` were compiled against a clone of the repository at the same commit with Lean 4.34.1 (`frame_independence/BUILD.md`). No file from the repository is copied here.

## Credit

Andrew V. Sutherland's checks (math.mit.edu/~drew/gln); issue #179 (LostInIntrospection); mathadoor-labs/gln-independent-audit (Kasım Emre Aksoy); issues #118, #137, #155, #186, #107, #167, #181, #4, #140; the gln atlas (#206); issue #236 (Impius-Lab); itzikgolo's comments on issue #235. Points first raised there are credited where they appear.

This work was AI-assisted. Anuja Khatri.
