import FormalConjectures.OEIS.«120424»

-- Reduction OeisA120424.conjecture2.R2 of Half-Fibonacci sequence — conjecture2
-- Credit: @autoashandrew
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The checked-range / open-tail split of reduction R1, with the boundary corrected.
-- In R1 the checked range was stated for M <= 14, which fails at M = 14: it would need an
-- index n with 14 < n and n <= 14. The computed witnesses n = 1, 2, 5, 14 pass exactly the
-- bounds M <= 13, so here the checked range ends at 13 and the tail starts at 14.

namespace OMA.R_OeisA120424_conjecture2_R2

/-- The checked range: every `M <= 13` is passed by an `n <= 14` whose two following terms
differ by one (the witnesses are `n = 1, 2, 5, 14`). -/
def H1 : Prop :=
  ∀ M : ℕ, M ≤ 13 → ∃ n : ℕ, M < n ∧ n ≤ 14 ∧
    (OeisA120424.a (n + 1) = OeisA120424.a n + 1 ∨ OeisA120424.a n = OeisA120424.a (n + 1) + 1)

/-- The open tail: every `M >= 14` is passed by some `n > M` whose two following terms
differ by one. -/
def H2 : Prop :=
  ∀ M : ℕ, 14 ≤ M → ∃ n : ℕ, M < n ∧
    (OeisA120424.a (n + 1) = OeisA120424.a n + 1 ∨ OeisA120424.a n = OeisA120424.a (n + 1) + 1)

theorem main : H1 → H2 → type_of% @OeisA120424.conjecture2 := by
  intro h1 h2 hfin
  obtain ⟨M, hM⟩ := Set.Finite.bddAbove hfin
  have hgt : ∃ n : ℕ, M < n ∧
      (OeisA120424.a (n + 1) = OeisA120424.a n + 1 ∨
        OeisA120424.a n = OeisA120424.a (n + 1) + 1) := by
    by_cases h : M ≤ 13
    · obtain ⟨n, hn1, _, hn3⟩ := h1 M h
      exact ⟨n, hn1, hn3⟩
    · exact h2 M (by omega)
  obtain ⟨n, hn1, hn2⟩ := hgt
  exact absurd (hM hn2) (Nat.not_le_of_lt hn1)

end OMA.R_OeisA120424_conjecture2_R2
