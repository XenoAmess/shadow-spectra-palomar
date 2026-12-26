# Lower Shadow Spectra of Uniform Families of Fixed Size

Lean companion to [Jin Xu, preprint v2](https://doi.org/10.5281/zenodo.25663476).
[Paper identifiers](paper-release.json) · [MIT license](LICENSE)

The lower shadow of a family of distinct k-sets consists of the
(k−1)-sets obtained by deleting one element. For example, 14 distinct
10-sets can have any shadow size between 79 and 140 except 86. See
`Shade.example_row`. The paper gives an arithmetic membership test for
1 ≤ t ≤ 2k and a finite recurrence valid for arbitrary positive t.

## Check the proofs

With the pinned Lean and Mathlib versions and the dependencies installed,
run `lake build Solution Challenge` and `lake comparator --json` on Linux
with bubblewrap. For the official mechanical preflight use the pinned
workflow in this repository with the exact main commit as input.

[Solution](Solution.lean) imports [Coverage](Coverage.lean) and, through it,
[Shadow](Shadow.lean). This proof chain has no placeholders. All 93 original
theorems are retained. The module headers and the
visibility of mask functions support modular export. The 17 statements
in Coverage make intermediate steps, displayed examples and table counts
separate verification targets. The v2 archive includes them in
`companion/Coverage.lean`. The paper also cites the
[original proof snapshot](https://github.com/XenoAmess/shadow-spectra-palomar/tree/76510ff7d31f70888e46a6ae7cf87724fcabbff0).

[Challenge](Challenge.lean) imports only Mathlib. It gives the definitions
and statements with placeholder proofs for comparison against Solution.
The [configuration](comparator.json) lists all 110 theorem targets.
The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.
The kernels check proof terms. The correspondence with the paper can be
inspected in the table below and in [formalization.yaml](formalization.yaml).
Mechanical preflight is distinct from registry submission and peer review.

Jin Xu ([ORCID](https://orcid.org/0009-0006-3097-0405)) maintains this
project. OpenAI ChatGPT and Codex assisted in the research, writing,
computations, proof development and verification setup.

## Statement index

All names below belong to the namespace `Shade`. A theorem may support
more than one part of the paper. The deficit is t times k minus the
shadow size. Ground sets of size n use labels from 0 through n−1.

| Group | Location in v2 | Lean targets |
| --- | --- | --- |
| S | §1 Thm 1, eqs 1–2 | `shadow_formula`, `full_test`, `classification`, `necessary`, `sufficient`, `to_shadow`, `rank_one`, `pair_bound`, `correction_intervals`, `interval_spectrum`, `from_finite`, `finite_support`, `tri_step`, `earlier_range` |
| G | §1 Thm 2, §6 | `gaps`, `four_all`, `four_strict`, `four` |
| E | §1 examples | `initial_columns`, `gap_example`, `example_row`, `example_fifteen`, `displayed_gaps`, `ground_example` |
| B | §2 Lemma 4, eqs 3–4 | `deficit_union`, `block_spec`, `split_part`, `support_bound`, `upper_deficit`, `shadow_union`, `shadow_single_card`, `shadow_le`, `part_block`, `cross_le`, `max_exists`, `deficit_le_tri`, `max_one`, `H_equal`, `H_difference` |
| C | §3 eq 5 | `cross_eq`, `two_blocks`, `three_blocks`, `padding`, `sufficient`, `pick_inter` |
| F | §4 Lemma 5, eq 6 | `forced`, `rigid`, `large_good`, `lemma_five`, `full_remainder` |
| W | §5 Lemma 6, eqs 7–8 | `stars`, `code_bound`, `walk`, `H_middle`, `necessary`, `lemma_six` |
| A | §5.1–5.2 eq 9 and table | `low_good`, `small_good`, `small_table`, `greedy`, `equation_nine`, `next_bound`, `arithmetic_count` |
| N | §1 Thm 3, §7 | `one_size`, `two_largest`, `least_labels`, `labels_deficit`, `complete_iff_labels`, `top_two`, `minimum_ground`, `ground_upper`, `large_rank_ground` |
| L | §1 examples, §7 | `top_lower`, `triple_not_one`, `exceptional_pairs`, `pair_bound_zero`, `triple_bound_zero`, `exceptional_shadows` |
| U | §3, §7 eq 10 | `three_blocks_spec`, `Seed.realized`, `seed_square`, `in_block`, `two_seed`, `seed_good`, `test_seed`, `pair_pad`, `reserve_pad`, `reserve_pad_core`, `equal_color_free`, `reservoir`, `short_reservoir` |
| V | §7 table | `familyCheck_sound`, `ground_table`, `demanded_spec`, `demanded_realized`, `witness_counts` |
| P | §8 growth | `Grow.union_bound`, `extract_piece`, `relabel`, `add_realized`, `Canonical.grow`, `Canonical.uniform`, `Canonical.support`, `canonical_relabel_map`, `canonical_relabel` |
| R | §8 Thm 7 | `decompose`, `recurrence`, `recurrence_step`, `shadow_recurrence`, `canonical_deficit`, `canonical_step`, `Spectrum.positive` |
