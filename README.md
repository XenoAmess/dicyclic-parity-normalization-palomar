# Finite parity cancellation and the normalization in Section 4

Jin Xu · [Parity limits for subgroup permutability in generalized dihedral and dicyclic groups](https://doi.org/10.5281/zenodo.25728325) · [ORCID](https://orcid.org/0009-0006-3097-0405)

This is a supplementary proof snapshot for preprint v3. It contains a single
Lean solution with Std as its only direct import. The paper and its two
archives remain available at the version DOI above. For the probabilistic
and group-theoretic results see the proof index in the verification archive.

## Scope

- Dicyclic.Newton proves the expansion in equation (14).
- Dicyclic.Cancellation proves the difference identity, the scalar recurrence
  and cancellation in Lemma 4.2 for commutative rings with identity. In the
  recurrence the multiplicity is n+2. For odd multiplicities it is 2n+1.
- Dicyclic.Diagnostics.even_product evaluates the even case over the rationals.
- Dicyclic.Normalization.summand proves the termwise comparison on page 10.
  Here q denotes the general base Q, v is the inverse of Q^m, and t is the
  inverse of z. The parameter alpha is Q v z. The Gaussian coefficient is
  defined by its row recursion. The theorem clears both denominators, so it
  implies the quotient identity whenever those denominators are invertible.
  Termination at the next index follows from termination. The theorem
  specialize_two recovers the polynomial summand in the manuscript.

All results concern finite sums and products. The comparison uses no infinite
series identity. The new proofs of the normalization accompany the original
Newton and cancellation proofs and the rational product from the v3 archive.

## Verification

Use Lean 4.37.1 and run `lake build Solution`. The exact list of 29 comparison
targets is in comparator.json. Challenge.lean provides the statements and
definitions with proof placeholders. Solution.lean contains complete proofs.
The Palomar workflow requests a full mechanical preflight only.

Jin Xu directed the research and participated in the formalization.
OpenAI Codex assisted in mathematical arguments, Lean proofs, testing and
preparation of comparison statements. Code and configuration use the MIT license.
