# Ideal secret sharing schemes and matroids in Lean 4

A secret sharing scheme is *perfect* if some groups of participants can compute the secret from their
shares, and the other groups learn nothing about it. It is *ideal* if, in addition, no share is longer
than the secret. This is a Lean 4 and Mathlib proof that every ideal scheme comes from a matroid, a
theorem of

> E. F. Brickell and D. M. Davenport, *On the classification of ideal secret sharing schemes*, Journal
> of Cryptology 4 (1991), pp. 123-134. [doi:10.1007/BF00196772](https://doi.org/10.1007/BF00196772)

The version that was read is the extended abstract of the same title in Advances in Cryptology -
CRYPTO '89, LNCS 435, pp. 278-285. Page numbers refer to it. The journal version was not read, and may
fix the gaps below.

## Gaps in the paper

Theorems 1, 3 and 4 are correct as stated. The extended abstract proves only a special case, called
rank 2, and leaves the general proofs to the final paper. Formalizing it exposed these gaps:

1. **Theorem 2 is stated for nearfields, where the obvious proof fails** (p. 281). It says that a
   connected matroid represented by vectors over a finite nearfield has an ideal scheme. A nearfield has
   only one of the two distributive laws. Over a field, the table of all products `u · v` is such a
   scheme. Over the nearfield with nine elements, some four vectors represent a connected matroid, but
   in their table two participants who cannot compute the secret can sometimes rule out some of its
   values: `nearTable_not_isPerfect` in [`Nearfield.lean`](BrickellDavenport1991/Nearfield.lean). This
   does not refute Theorem 2, since that matroid has other ideal schemes. We do not know if Theorem 2
   holds for all nearfields. For fields it does: `isIdeal_port`.
2. **Theorem 6 is false for a single clique** (p. 283). It says that every disjoint union of cliques is
   the complement of the graph `G(M)` of some rank 2 scheme. For one clique, `G(M)` has no edges, but
   rank 2 requires a pair that knows the secret when neither member does, which is an edge. The proof
   uses a 2-out-of-`n` threshold scheme, which needs `n ≥ 2` cliques. (Not formalized.)
3. **Theorem 7 does not show that the matroid is connected** (p. 283). The statement says so, but the
   proof checks only the matroid axioms. It is true: `IsIdeal.exists_connected_matroid`.

Smaller slips: the proof of Theorem 5 needs Lemma 2 besides Lemma 1 to put the participants who know
the secret alone into `A` (p. 282), and the proof of Theorem 8 cites Theorem 5 where it uses Theorem 6
(p. 283).

The hypothesis that every participant is needed, which the paper includes, cannot be dropped:
`no_matroid_unneeded` in [`Examples.lean`](BrickellDavenport1991/Examples.lean).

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

**Theorem 1 as printed.** The groups where some share is determined by the others are the dependent
sets of a connected matroid (`IsIdeal.exists_connected_matroid`).

**The matroid depends only on the access structure**, not on the scheme (`IsIdeal.determines_congr`).

**Theorem 3.** Given the shares of a group, any other share is either determined, or can still have
every value (`determines_or_free`).

**Theorem 4.** In the second case, each value appears in the same number of rows. So if the dealer
picks a row at random, the group learns nothing in the usual sense of probabilities either
(`IsIdeal.card_eq_of_not_determines`).

**Theorem 2, for fields.** If the matroid comes from vectors over a finite field, its port has an ideal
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

The extended abstract has no proof of the general case. The outline here comes from section 3 of

> L. Csirmaz, *Secret sharing and duality*, 2020. [arXiv:1909.13663](https://arxiv.org/abs/1909.13663)

which proves a more general theorem of Blakley and Kabatianski with entropies.

The main step is `determines_or_free`. Csirmaz proves the matching statement for some member of each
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
| [`Connected.lean`](BrickellDavenport1991/Connected.lean) | Theorem 1 as printed: the matroid is connected |
| [`Count.lean`](BrickellDavenport1991/Count.lean) | Theorem 4: equally likely values |
| [`Linear.lean`](BrickellDavenport1991/Linear.lean) | Theorem 2 for fields: schemes from vectors |
| [`Nearfield.lean`](BrickellDavenport1991/Nearfield.lean) | Gap 1 |
| [`Examples.lean`](BrickellDavenport1991/Examples.lean) | Four participants in a row, a participant that is not needed |

To trust the results, read the definitions in `Scheme.lean` and the statements above.

## Modelling choices

- As in the paper, a scheme is a table and "learns nothing" means that every secret is still possible,
  for every row.
- The paper asks that every share has exactly as many possible values as the secret. Here a share may
  have fewer, and the equality is proved (`IsIdeal.card_eq`).

Not covered: the separate proofs for rank 2 (Theorems 5 to 8), ideal schemes for matroids that do not
come from vectors, and matroids without any ideal scheme.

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
