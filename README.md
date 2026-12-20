# Degree-monotone path saturation at order 6m+2

This repository contains the Lean formalization of the degree-monotone path saturation result. [Verification evidence](VERIFICATION_EVIDENCE.md) describes the local checks, including an unsandboxed Comparator run. [Provenance](PROVENANCE.md) records the mathematical sources and AI assistance. Palomar verification and independent human review remain outstanding.

## Mathematical account

For each integer `m ≥ 1`, the intended statement says that the minimum edge count of a finite simple graph on `6m+2` vertices that is saturated for degree-monotone paths on five vertices equals `7m+4`. Saturation means there is no such path before insertion and each missing edge creates one in the augmented graph; graph degrees are recomputed, ties are allowed, and the witness need not use the inserted edge. Disconnected graphs are included. The source problem is due to [Caro, Lauri and Zarb](https://arxiv.org/abs/1409.5213); [Davoodi](https://arxiv.org/abs/2612.23384) and [Ranđelović](https://arxiv.org/abs/2612.26514) provide related bounds and structural arguments.

The Solution combines a graph construction giving `7m+4` edges with a lower bound. The lower-bound development first obtains the existing `7m+3` lower bound, then rules out equality by analyzing degree budgets, the high-degree core, leafless profiles and the possible leaf case. The Lean proof of the exceptional eight-vertex leaf case uses a normalized finite computational certificate. The only audited transitive axioms of the original final theorem are `propext`, `Classical.choice`, and `Quot.sound`.

The formalization was developed with AI assistance under the direction of Shin Young Jae, the author and responsible maintainer. The result's novelty and priority remain unverified. The standalone formalization is distributed under the [MIT license](LICENSE).


### Relation to the prior bounds and structural arguments

Davoodi's [Theorem 1.1](https://arxiv.org/html/2612.23384v1#S1) proves σ_q(n) ≥ ⌈7n/6⌉ for n > q ≥ 4. With q = 4, n = 6m+2, and m ≥ 1, this gives h(6m+2,5) = σ_4(6m+2) ≥ 7m+3. The Lean declaration `residue_two_base_lower` in `LowerCounting.lean` proves this specialized bound from formalized degree and incidence identities, rather than assuming Davoodi's theorem as an axiom. The same development adapts the local-maximum insertion argument and degree-two and leaf restrictions in Davoodi's Lemmas 2.1–2.2 and the incidence counting in Sections 2–3.

Ranđelović's [Observation 5 and Lemmas 6–8](https://arxiv.org/html/2612.26514v1#S2) analyze newly monotone paths after edge insertion, restrictions on leaves and degree-two components, and isolated vertices of the high-degree core. The Lean development proves corresponding statements for the present five-vertex target, including `localMaxima_insert_prefix` and `deficient_localMaxima_adj` in `InsertionObstructions.lean`, and `no_low_degree_triple`, `leaf_unique_of_saturated`, and `high_core_isolate_unique` in `LowDegreePaths.lean`. `saturation_counting_identities` in `LowerCounting.lean` formalizes degree and edge counting used in the lower-bound analysis. The exact `7m+4` result also requires the construction and the exclusion of the `7m+3` case; those conclusions are not attributed to either paper.

## Build

With the pinned Lean toolchain and dependencies available, `lake build` builds the Solution through the root `MathResearch` module. The Challenge is a separate input selected by `comparator.json` and can be built explicitly with `lake build MathResearch.Projects.Research001.Challenge`.
