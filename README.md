# Ideal secret sharing schemes and matroids in Lean 4

A secret sharing scheme is *perfect* if some groups of participants can compute the secret from their
shares, and the other groups learn nothing about it. It is *ideal* if, in addition, no share is longer
than the secret. This is a Lean 4 and Mathlib proof that every ideal scheme comes from a matroid, a
theorem of

> E. F. Brickell and D. M. Davenport, *On the classification of ideal secret sharing schemes*, Journal
> of Cryptology 4 (1991), pp. 123-134. [doi:10.1007/BF00196772](https://doi.org/10.1007/BF00196772)

## Gaps in the paper

**Not compared yet.** The 1991 paper was not available, so this repository makes no claim about gaps in
it. The statement and the outline of the proof come from section 3 of

> L. Csirmaz, *Secret sharing and duality*, 2020. [arXiv:1909.13663](https://arxiv.org/abs/1909.13663)

which proves a more general theorem of Blakley and Kabatianski with entropies. The proof of that
theorem (Theorem 18) has no gap that we found.

One hypothesis is easy to overlook: every participant must be needed by some group. Without it the
theorem is false, even for ideal schemes: `no_matroid_unneeded` in
[`Examples.lean`](BrickellDavenport1991/Examples.lean).

## Results

A scheme is a table `C`. The columns are the secret `s` and the participants, and each row is one way
of giving out a secret and its shares. `Determines C A x` says that the entries in the columns `A`
determine the entry in column `x`.

**The theorem.** The entries that a group can compute are its closure in exactly one matroid.

```lean
theorem IsIdeal.existsUnique_matroid (h : IsIdeal C s Γ) (hΓ : Connected s Γ) :
    ∃! M : Matroid E, M.E = Set.univ ∧ ∀ A x, x ∈ M.closure A ↔ Determines C A x
```

So the access structure is a *port* of the matroid: a group knows the secret exactly when `s` is in its
closure (`IsIdeal.exists_port`). The minimal groups that know the secret are the circuits through `s`,
without `s` (`minimal_port_iff`).

**The matroid depends only on the access structure**, not on the scheme (`IsIdeal.determines_congr`).

**A partial converse.** If the matroid comes from vectors over a finite field, its port has an ideal
scheme.

```lean
theorem isIdeal_port [Finite F] {M : Matroid E} (v : E → V)
    (hv : ∀ A x, x ∈ M.closure A ↔ v x ∈ Submodule.span F (v '' A)) (s : E) :
    IsIdeal (linearTable F v) s (port M s)
```

**An access structure without an ideal scheme.** Four participants are in a row, and two neighbours
are enough to know the secret. Then some share must be longer than the secret
(`not_isIdeal_pathAccess`).

## The proof

The main step is `determines_or_free`: given the shares of a group, any other share is either
determined or can still have every value. Csirmaz proves the matching statement for some member of each
group by computing with entropies. Here the rows of the table are combined directly, without
probabilities. The step from some member to all of them is an induction on the size of the group, and
uses that all shares have the same number of values. The exchange property of matroids then follows
from the exchange lemma for two columns, `Free.exchange`.

## Contents

| File | Contents |
|---|---|
| [`Scheme.lean`](BrickellDavenport1991/Scheme.lean) | Perfect and ideal schemes, the exchange lemma |
| [`Dichotomy.lean`](BrickellDavenport1991/Dichotomy.lean) | A share is determined or free |
| [`Matroid.lean`](BrickellDavenport1991/Matroid.lean) | The theorem, uniqueness, ports and circuits |
| [`Linear.lean`](BrickellDavenport1991/Linear.lean) | Schemes from vectors |
| [`Examples.lean`](BrickellDavenport1991/Examples.lean) | Four participants in a row, a participant that is not needed |

To trust the results, read the definitions in `Scheme.lean` and the statements above.

## Modelling choices

- There are no probabilities. "Learns nothing" means that every secret is still possible, for every
  row. A scheme with probabilities that is perfect in the usual sense gives such a table: its rows are
  the cases with positive probability. This step is not formalized.
- "No longer than the secret" compares numbers of possible values, not entropies.

Not covered: ideal schemes for matroids that do not come from vectors, and matroids without any ideal
scheme.

## Build

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
lake env lean scripts/Axioms.lean
```

The last command fails if any declaration uses an axiom other than `propext`, `Classical.choice` and
`Quot.sound`.

## License

[Apache 2.0](LICENSE)
