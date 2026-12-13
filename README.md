# Directed selection from two local lists

[中文摘要](README.zh-CN.md) · [Proof and bounds](NOTE.md) · [Lean](MultiScale.lean) · [Reproduce](#reproduce)

How can two parties, each seeing only its own subset of a universe, point to a place where the larger set gains an element? The lists must be fixed functions of the local inputs and work simultaneously for every eligible pair.

For $k\ge2$, put $m=k^{30}$ and $D=k^{25}$. There is a single map $T$ taking subsets of $[m]$ to lists of at most **$81k^{20}$ distinct coordinates** such that

$$
|A|+D\le |B|
\quad\Longrightarrow\quad
(B\setminus A)\cap(T(A)\cup T(B))\ne\varnothing.
$$

The sets may be incomparable. For example, if the two sign masks have both gains and losses, the guarantee uses the **net gain**. It makes no promise for a large symmetric difference with zero net gain.

| Result | List size per input | Status |
|---|---:|---|
| One prescribed cut between the cardinalities, gap $D$ | $5k^{20}$ per side | [Lean · atCut](Directed.lean#L10), specialized using the upstream numerical lemma |
| One map for all cardinalities, gap $2D$ | $10k^{25}$ | [Lean · directed](Directed.lean#L37) |
| Dyadic lists for the same $m$, gap $D$ | $81k^{20}$ | [Lean · directedShort](MultiScale.lean#L148) |
| A dyadic choice of cuts for arbitrary $m,D$ | $O(m^{3/2}/D)$ | [Written corollary](NOTE.md#3-a-shorter-list-by-varying-the-scale) |

The coordinate witness does not estimate a general inner product. The [counting obstruction](NOTE.md#4-what-the-lists-cannot-estimate) explains why sublinear lists of positions and signs can fail even on balanced inputs.

## Prefix masks

When each column is an initial segment, the [prefix note](PREFIX.md) proves the exact optimum for a left-only list. With $K=k^{10}$ columns of height $J=k^{20}$ and gap $D=k^{25}$ the optimum is $k^{10}-k^5+1$. If the relative gap is bounded below by a **fixed** positive constant, two local lists suffice with $O(k^5)$ slots per side. Both conclusions use the extra column structure. The unrestricted bound above is unchanged.

## Reproduce

With [Lean and Lake](https://lean-lang.org/install/) available, run these commands in this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v RuzsaUniformColoringSelection
lake env leanchecker -v Directed
lake env leanchecker -v MultiScale
lake env leanchecker -v PrefixGap
```

Lean 4.36.0 and the exact mathlib revision are pinned. The reported results in `PrefixGap.lean`, `MultiScale.lean` and `Directed.lean` print dependencies on `propext`, `Classical.choice` and `Quot.sound`. The unmodified upstream file uses the earlier module syntax, so Lake may report module-system warnings. The explicit specialization to $81k^{20}$ is kernel-checked. The arbitrary-$m$ asymptotic estimate and the counting obstruction are written proofs.

## Provenance

This project extracts a consequence of the two-sided rule in [Cinna Davis’s uniform-progressions project](https://itsdavis.com/solved-conjectures/results/ruzsa-uniform-progressions/). The [original coloring proof, §1](https://github.com/1337isnot1337/solved-conjectures/blob/3610dad48596136a808425544d0a2054d0e772ba/results/ruzsa-uniform-progressions/coloring.md) and its Lean theorem assume nesting for the final selection statement. The intermediate rule already provides the needed disjointness and direction. We make no priority claim.

The upstream project credits OpenAI Codex and Claude, including Claude’s contribution to the Lean selection lemma. Its [source file](vendor/RuzsaUniformColoringSelection.lean) is included unchanged under the [upstream MIT license](vendor/LICENSE). See [source details](vendor/README.md). The extension and exposition here were prepared with OpenAI Codex. The mathematical notes have not undergone independent peer review.
