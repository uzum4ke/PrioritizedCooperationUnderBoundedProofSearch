import PriorityGames.Statements
import Foundation.FirstOrder.Arithmetic.Basic

/-!
# Arith

The arithmetization toolkit: definable functions with provable equations, internal syntax for
the surface coding, the diagonal lemma, and the bridge to Foundation's provability predicate.

**Allowed imports.** `PriorityGames.Meta`, `PriorityGames.Statements`, `PriorityGames.Abstract`
(owner decision, 2026-12-07, for the reader lemmas and the standard semantics), `PriorityGames.Lob`
(owner decision, 2026-12-07, M19, for its syntax and encoding lemmas), Mathlib and all of
Foundation. `scripts/check_hygiene.py` enforces this.

**Milestones.** M17a, M17b, M18, M19, M20a, M20b, M20c, M20d, M20e, M21a, M21b, M21c, M21d.

**Contents so far.**

* `Trial/` (M17a): the trial that settled decision 2. `Trial/HandWritten.lean` defines the word
  layer by hand-written Σ₁ formulas and `Trial/Compiler.lean` compiles programs of a small
  first-order language to Σ₁ graphs. The word layer of `HandWritten.lean` is also the production
  one: `Ground.lean` builds on it.
* The definitional extension of Appendix B (M17b), proved semantically through completeness of
  PA:
  * `Syntax.lean`: ordinary syntax and free slots of translated formulas;
  * `Semantics.lean`: surface formulas in an arbitrary model, soundness and completeness;
  * `Graph.lean`: value graphs and the graph translation in a model;
  * `Extension.lean`: `valueGraphUnique` and `translation15`, the frozen statements
    `ValueGraphUnique` and `Translation15` of `Claims/Phase5.lean`;
  * `OfFoundation.lean`: registry entries from Foundation's Σ₁ definitions, and the provider laws
    for such an entry (`entryLaws_graphOf`);
  * `Ground.lean`: registry entries `0` to `3`, the graphs of `cat`, `dec`, `len` and `quot`,
    correct in ℕ and with every provider law.
* Numeral instantiation and the diagonal lemma (M18):
  * `WireExact.lean`: a word that reads as a formula is that formula's encoding;
  * `Machine.lean`, `MachineComplete.lean`: a one-pass reading machine for `inst`, sound and
    complete (`instcode_eq`);
  * `Inst.lean`: the machine, Horner numerals, `inst` and `d` as compiler programs, correct in ℕ;
  * `InstModel.lean`: Horner's rule (`numcodeM_horner`) and the instance equation
    (`instM_formula`) in every model of IΣ₁; registry entries `4` and `5`, the graphs of `d` and
    `inst`, with every provider law;
  * `Diag.lean`: the fixed point `fixpt G` in every model of PA (`sat_fixpt`) and in PA
    (`fixpt_paThm`), the parameterized diagonal lemma for PA over every graph provider
    (`diagonal`) and the field `diag` of `CertLaws` (`certLaws_diag`).
* The bridge to Foundation's provability (M19):
  * `Vars.lean`: occurrences of free variables; the graph translation and the lowering keep the
    scope;
  * `Logic.lean`: the fields `mp`, `allMp`, `taut`, `spec`, `ltMono`, `groundEq` and `groundLt`
    of `CertLaws` for every installation over PA whose registry is a graph provider;
  * `Hilbert.lean`: the payload calculus as an inductive predicate (`HProv`) and its soundness in
    PA (`paThm_of_payload`);
  * `Encode.lean`: every derivation is the end of an accepted payload (`payload_of_hprov`);
  * `Kalmar.lean`: every tautology of the `→`, `⊥` fragment is derivable (`hprov_of_taut`);
  * `Equality.lean`: quantifier rules at fresh variables, equality, and a replacement theorem
    (`hprov_normF_iff`);
  * `Translate.lean`: Foundation's formulas of `ℒₒᵣ` as surface formulas (`tr2`), commuting with
    rewritings (`tr2_rew`);
  * `Simulate.lean`: Foundation's sequent calculus simulated in the payload calculus
    (`hprov_of_sThy`);
  * `Complete.lean`: completeness of the payload calculus for PA; payloads and PA agree on the
    ordinary sentences (`payload_iff_paThm`), and the field `base` of `CertLaws` (`thm_base`).
* The syntax layer of the checker as compiler programs, each computing its function on word codes
  in ℕ (M20a):
  * `Scan.lean`, `ScanComplete.lean`: one scanner for the whole substitution family, which emits
    a hole at each variable and template argument, sound (`fEnc_bind`) and accepting exactly the
    encodings (`lang_of_accepts`);
  * `ScanProg.lean`: the scanner as programs (`scanP_nat`, `outP_nat`);
  * `Subst.lean`: `shift`, `subst`, `instantiate`, `general`, `many` and `plug`, the tests
    `scope ≤ s` and `frees`, and the flags `ordinary` and `noParam`;
  * `Wire.lean`: the wire fields `chunk`, `numField` and `hexField`, `decodeWord`, and `numer`;
  * `ReadProg.lean`: the readers with payload declarations and template arguments, by a table
    over fuel (`readTermAllP_nat`, `readFormulaAllP_nat`, `readSynAllP_nat`);
  * `LowerProg.lean`: tables of attributes over the positions of a word (`attr_table`), and
    `lower` (`lowerP_nat`);
  * `TrProg.lean`: the graph translation `tr gs` for every registry `gs` (`trP_nat`).
* The checker installed (M20c):
  * `PayloadProg.lean`: the payload calculus `payload` as a program (`payloadP_nat`);
  * `CertProg.lean`: the certificate checker `cert`, `decode` and `checkC` as programs, for both
    values of the padding flag, by a table over fuel (`decodeCP_nat`, `checkCP_nat`);
  * `Verifier.lean`: the verifiers `V` and `V†` by diagonalization, with the verifier fixed point
    (16) in ℕ (`verifierSpec`) and in PA (`verifier_paThm`); erasure (Proposition 32): the end of
    an accepted closed certificate is a theorem of PA (`decode_paThm`), the field `erasure` of
    `CertLaws` (`certLaws_erasure`) and the verifier part of the field `wf` (`certLaws_wf_vf`).
* Checker foundations in every model of IΣ₁ and of PA (M20b):
  * `WordModel.lean`: words in a model: concatenation, lengths and bytes;
  * `NumeralModel.lean`: the code of a numeral by Horner's rule, its length bounds, and `numer`;
  * `TableModel.lean`: stacks and the table equation (`nthM_tableM_succ`);
  * `WireModel.lean`, `HexProg.lean`: slices, separators and hexadecimal fields at any position of
    any word, and the program `xfieldP` that prints a field;
  * `VerifierModel.lean`: the verifier at any values of a model of PA (`sat_verifier_iff`), and
    `ConcreteOps`, which fixes the meaning of `len`, `quot` and `inst`;
  * `TransportModel.lean`: fields inside a window, one round of the checker table, and the
    transport of a modus ponens node into a larger word (`mp_transport`).
* The checker engine in every model of IΣ₁ (M20d):
  * `RunModel.lean`: the instance machine from any state on any word of the model, on
    concatenations (`runA_wcat`, `outA_wcat`), and the code of a numeral as a block
    (`isBlock_numcodeM`);
  * `PrintModel.lean`: printed words with words of the model in the free slots (`fPrintM`), and
    printer expressions in a model (`printerM_formulaPrinter`, `printerM_cast`);
  * `TemplateModel.lean`: the template principle (`run_formulaM`): a printed formula is accepted
    (`acceptAtP_fPrintM`) and closed (`instM_fPrintM_closed`), and specialization works on printed
    templates (`instM_specBody`);
  * `NodeModel.lean`: the node equations of the checker table (`mp_node`, `spec_node`, `cmp_node`,
    `qhole_node`) and its leaves (`word_leaf`, `input_leaf`, `input_leaf_verifier`).
* Uniform bounded quotation in PA (M20e):
  * `TableTransport.lean`: entries of the checker table move into any word holding the certificate,
    at any larger fuel (`tabM_transport`, `leaf_transport`), by a Π₁ induction on the rounds;
  * `LengthModel.lean`: the length recursion (17) and the thresholds inside a model
    (`length_sq_le`, `thresholdM`, `grade_step`), and the length of a printed scheme beyond its
    cutoff (`schemeM_len`);
  * `EntryModel.lean`: the entries of printed node words (`entry_mp`, `entry_spec`, `entry_cmp`,
    `entry_qhole`, `entry_leaf`), and acceptance from the root entry (`accept_of_entry`);
  * `SchemeModel.lean`: the induction on certificate schemes (`scheme_entry`) and acceptance of a
    printed scheme with its length bound (`scheme_accept`);
  * `Uniform.lean`: the box in a model of PA (`sat_boxDiv_iff`), the PA-uniform form of
    Proposition 33 (`uniform_paThm`) and the field `uniform` of `CertLaws` (`certLaws_uniform`).
* The graphs of `β` and `good`, and the completed registry (M21a):
  * `DecProg.lean`: `dec`, `rdec` and `readCanonical` as programs, identified with the
    hand-written functions in every model of IΣ₁ (`decP_eval`, `rdecP_eval`);
  * `TextProg.lean`: byte classes, scans, occurrences, lines (`linesP_nat`), `validtext`,
    identifiers and the reserved words;
  * `MenuProg.lean`: membership in a stack, `numbertag`, `aid`, `menugood`, `getmenu` and
    `validid`;
  * `CanonProg.lean`: the canonical line classifier (`canonaskP_nat`, `classifyP_nat`,
    `headnameP_nat`);
  * `ParseProg.lean`: the parser on classified lines and the full parser `parseText`
    (`parseTextP_nat`);
  * `LadderProg.lean`: the ladder print and `ladread` by extraction and reprint (`ladreadP_nat`);
  * `BetaProg.lean`: `head` and `β` on codes (`betaP_nat`);
  * `GoodProg.lean`: the recognizer `good` on codes (`goodP_nat`);
  * `Registry.lean`: registry entries `6` and `7`, the registry `gsC` of all eight graphs, the
    provider `graphProvider_gsC`, `concreteOps_gsC`, and the readings `provOps_gsC_*` of its
    operations in every model of PA.
* The literal parser and source-level programs (M21b):
  * `LiteralProg.lean`: literal rows and the shared tree parser, `treeview` and `ret`
    (`parseRawP_nat`, `treeviewP_nat`, `retP_nat`);
  * `CompileProg.lean`: the compiled instruction list and its fetch
    (`compileP_nat`, `fetchP_nat`);
  * `RegisterProg.lean`: register-machine program codes, instruction decoding and register
    writes (`rmProgramP_nat`, `rmInstrP_nat`, `writeRegP_nat`);
  * `RankProg.lean` and `NameProg.lean`: shortlex rank words and word names
    (`rankwordP_nat`, `nameP_nat`);
  * `ValueProg.lean`: ground term evaluation (`tevalP_nat`).
* The trace check and return predicate (M21c):
  * `GoalProg.lean`: closed-term substitution by the instance machine and the codes of the
    interpreter's query goals (`instTP_nat`, `eventgoalP_nat`);
  * `ElabProg.lean`: the program for contextual decoding (`elaborateP_nat`);
  * `StepProg.lean`: the transition on paired configuration codes (`stepP_nat`);
  * `RunTrace.lean`, `RunProg.lean`: the step-count witness, its relation to first-return
    traces, the count checker and model iteration laws (`returns_iff_iterate`, `trCP_nat`,
    `iterM_add`, `iterM_halt`);
  * `Return.lean`: the three fixed points and their equations in ℕ and PA
    (`returnSpec`, `ret_paThm`, `retIff`).
* Literal retraction and determinism in PA (M21d):
  * `TextModel.lean`: splitting a word and bounding a nonempty byte run in a model;
  * `ValueProg.lean` and `NameProg.lean`: the value table on numeral, decimal-printing and
    concatenation blocks, and the naming fold in models of IΣ₁ (`tevalM_nameM`);
  * `LiteralRetraction.lean`: Proposition 8(a) and the name computation at each literal source
    as PA theorems (`literalRetraction_pa`, `name_paThm`);
  * `ReturnFunctional.lean`: compare two step counts at the same frame, in the model and in PA
    (`ret_functional_model`, `ret_functional_paThm`).
* Fixed templates at a free budget (M22a):
  * `TemplateStatement.lean`: frozen PA statements for the range, name, and ladder value;
  * `TemplatePA.lean` and `NameRun.lean`: evaluate the ladder name and identify its printed code
    with the name output of the concrete program (`ladderValue_pa`, `ladderName_pa`);
  * `FiniteStack.lean`, `TemplateText.lean`, `CanonicalModel.lean`, and `ParseModel.lean`:
    fixed line lists and the canonical parser on stacks with model-valued entries;
  * `TemplateParse.lean` and `TemplateRange.lean`: parse fixed opponent templates and read
    their leaf labels in PA (`parseTextP_opponent`, `opponentRange_pa`).
* Contextual calls at a free budget (M22b):
  * `GoodEntry.lean` and `GoalQueryModel.lean` verify both call entries and the goal
    selected by the tree's root query.
  * `ReadEntryModel.lean` verifies the installed syntax reader on model words.
    `ContextualDecoder.lean` uses it to check both contextual prefixes.

The import of `Foundation.FirstOrder.Arithmetic.Basic` above dates from the M1 scaffold: it checks
that Foundation's arithmetic builds with the pinned Mathlib.
-/
