# What the Lean development proves

The public statements use Lean 4.37.0-rc1. Names below are relative to Research.Query unless stated otherwise. The main comparison concerns bit probes to a truth table. Computation between probes is free.

## Model and quantifiers

Research.Foundations.B2 defines sequential circuits with two-input Boolean gates, shared wires, constants and output selection. The gate count excludes the inputs and constants. Yes L requires an implementation with at most L gates. No U requires **every** implementation to cost at least U gates. These endpoints are inclusive. Padding is used only for counting.

Model defines finite adaptive trees, the number of probes on a path, and a normalized real distribution over trees fixed independently of the input. Correct requires separate error bounds on every YES and every NO. The expected lower bound chooses a YES table after the law is fixed. The upper bound gives one law for all tables, including a uniform cap on every tree in its support. A nonadaptive tree has a fixed list and a decision function on the answer list. The fixed list may depend on the coins. The paper explains why an almost surely terminating procedure can be reduced to this finite model for a fixed finite promise.

## Endpoints

* **Tight.lean** proves tight for arbitrary real 0 < τ < α < β < 1. K, C and N precede n, L, U and the input in the quantifiers. The same upper law meets both the small-error and quarter-error bounds. The error is pointwise. The cap covers even off-promise tables.
* **Optimum.lean** defines the infimum over achievable real budgets, independently toggling nonadaptivity, worst-case cost and perfect YES acceptance. The proof of four_costs supplies an actual member and a lower bound for the set, so the real infimum applies to a nonempty bounded-below set. The worst-case definition includes every tree in the support. Zero-weight trees may be omitted.
* **Rounding.lean and OPS.lean** verify the exponential range and 1/n ratio for both the ceiling and floor-plus-one upper thresholds. The theorem ops bounds all the same infima between positive constant multiples of D/n for each fixed 0 < γ < 1 and positive real c.
* **ZeroError.lean** specializes the complementary theorem to exact correctness and real upper exponent β. For each positive integer k the loss is at most D/k eventually.

## Adaptive lower bound

| Modules | Role in the proof |
|---|---|
| Access, Probe, Bucket | The deadline counts repeated queries even when the simulation uses a cached answer. Signed expansion controls events decided by distinct equality probes with matching all-positive moments below the truncation depth. Incompatible positive answers have zero mass. |
| Uniform, Polynomial, BinaryField, Coordinates | A change of polynomial seed translates one selected value while fixing the other prescribed evaluations. The proof obtains exact independence from permutations of the uniform seed space. A binary extension field and coordinates are supplied for every positive arity. |
| Bank, Arithmetic, Lookup, Split, Physical, Coding | Blocks share prior wires. Horner evaluation uses binary basis products and XOR. The packed lookup builds the bank of low-variable functions once. The YES support proof includes the cost of selecting coefficients and comparing the final label. |
| Cap, Mix, Hidden | The capped simulation fixes labels outside one bucket. Exchange of independent coordinates justifies each hybrid. Counting overflow as acceptance gives a one-direction inequality for early acceptance. |
| Loads, LoadLaw, Overflow | On a reference path independent of the hidden hash, distinct probes give weights bounded by the column count. Mixed moments and a union bound control overflow. |
| Count, Lower | Padded circuit descriptions bound the number of implementations. One-hot encoding is injective. The uniform reference law is conditioned to the NO promise and the change in acceptance is bounded. |
| Model, Penalty, Dimensions, Adaptive | Expected cost transfer, explicit error estimates and dyadic rounding produce adaptive_lower. No distribution, field, circuit implementation or indistinguishability premise remains for the reader to supply. |

For each positive integer c, adaptive_lower supplies K and N for all n ≥ N with D ≤ L^c and U^c ≤ D^(c−1), where D = 2^n. Its conclusion is DL ≤ KU times the expected cost on some YES input at error 1/4. The formal proof uses independence order 64n, moment order n, bucket cap 2nQ and deadline floor(n/4)BQ. The multiplication circuit uses O(n³) gates. The paper presents a different choice of independence order and proves a stronger transcript comparison than the one direction needed here. The Lean theorem does not assert a lower bound on the expected cost of any particular NO input.

## Nonadaptive upper bound

| Modules | Role in the proof |
|---|---|
| Collisions, Pairs, Cells | Joint hit probabilities imply the disjoint-pair survivor bound. A large seed family contains a hash with a low collision count after at most twice the moment order many deletions. The diagonal is restored when passing to squared cell loads. |
| Concentration | Sequential averaging resamples one coordinate at a time and preserves uniform expectation. An exponential moment bound gives b times the mean charge at most twice the number of coordinates times the sensitivity when the zero set has density greater than 2^(−k) and kb² is at most the number of coordinates. |
| Directed, Repair, Shrink | Minimize the directed charge over acceptable colourings. Averaging translates and repairing all colours bounds the loss. With shrink factor a, choose b = (8a)² and clip at floor(8a times the current set size divided by the number of cells). Deletions, heavy cells and repair are all charged to the same round. |
| Membership, Dense | Polynomial evaluation, lookup of the colour vector and bit comparison implement membership. A consistent answer list supplies a small witness agreeing on that entire sample. Frequent consistency gives the required family for each remaining set of positive addresses. |
| Assembly, Rounds, Bounds | The physical compiler masks each witness and ORs the outputs, which agree on overlaps. It lists only the remaining positive exceptions. The resulting size bound contradicts the inclusive NO threshold. |
| Retain, FiniteUpper | The expected sample size is D divided by the colour count. At least half the mass survives the cap. The conditioned law is explicitly normalized. The tester accepts every YES with probability one. |
| UpperDimensions, UniformUpper, Exponents | The circuit and exception budgets fit for (t+2)^c D ≤ L^c. The cap obeys cap U ≤ 512c DL. The narrow-gap case reads the entire table. Taking t equal to the ceiling of 2^(τn) gives the stated error for all sufficiently large n. |

## Parameter choices

The upper proof chooses s = 32c, a = 2^floor(n/(16c)), k = t+2 and r ≥ k(8a)^4. These constants belong together. Substituting the larger paper clipping multiplier directly for a need not satisfy this inequality. In the wide-gap case K is the largest power of two at most U/(4sL). The proof covers the remaining positive addresses, whereas the paper covers all addresses.

## Perfect NO rejection

Research.Query.complementary appears in OneSided.lean. A positive-weight accepting path must rule out every NO completion. With loss 8nU, the expected lower bound is p(D−loss) on every YES input and some positive-weight path costs at least D−loss. For each positive integer k the proof gives k times the loss at most D eventually under U^c ≤ D^(c−1). The nonadaptive construction reads the table with probability p and otherwise rejects. Its expected cost is exactly pD. This establishes the asymptotic optimum. Setting p = 1 gives zero error. Positive p is essential for the path claim.

The named axiom reports and the dependency walk in Audit.lean check foundational dependencies. Semantic correspondence and novelty require separate review.
