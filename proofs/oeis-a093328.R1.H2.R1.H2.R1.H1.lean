import OMAReductions.R_oeis_a093328_R1_H2_R1_H2_R1

lemma aux_not_isSquare {q : ℕ} [Fact q.Prime] {a : ℤ}
    (ha0 : (a : ZMod q) ≠ 0) (ha : legendreSym q a = -1) :
    ¬ IsSquare (a : ZMod q) := by
  intro hsq
  have h1 := (legendreSym.eq_one_iff q ha0).mpr hsq
  rw [ha] at h1
  norm_num at h1

lemma aux_ls_neg_one {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hq4 : q % 4 = 3) :
    legendreSym q (-1) = -1 := by
  rw [legendreSym.at_neg_one hq2, ZMod.χ₄_nat_three_mod_four hq4]

lemma aux_ls_two {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hq8 : q % 8 = 7)
    (hqodd : q % 2 = 1) :
    legendreSym q 2 = 1 := by
  rw [legendreSym.at_two hq2, ZMod.χ₈_nat_eq_if_mod_eight]
  simp [hq8, hqodd]

lemma aux_natCast_ne_zero {q : ℕ} (hq : 23 ≤ q) {a : ℕ} (ha : a ≠ 0) (hlt : a < q) :
    ((a : ℕ) : ZMod q) ≠ 0 := by
  rw [Ne, ← Int.cast_natCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hdvd
  have hdvd' : q ∣ a := by exact_mod_cast hdvd
  have := Nat.le_of_dvd (by omega) hdvd'
  omega

lemma aux_ls_three {q : ℕ} [Fact q.Prime] (hq4 : q % 4 = 3) (hq3 : q % 3 = 2) :
    legendreSym q 3 = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hq0 : ((q : ℤ) : ZMod 3) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hdvd
    have hdvd' : 3 ∣ q := by exact_mod_cast hdvd
    omega
  have hq2' : ((q : ℤ) : ZMod 3) = 2 := by
    rw [Int.cast_natCast,
      show (2 : ZMod 3) = ((2 : ℕ) : ZMod 3) by norm_cast, ZMod.natCast_eq_natCast_iff]
    exact hq3
  have h12 : (1 : ZMod 3) ≠ 2 := by
    rw [show (1 : ZMod 3) = ((1 : ℕ) : ZMod 3) by norm_cast,
      show (2 : ZMod 3) = ((2 : ℕ) : ZMod 3) by norm_cast, Ne, ZMod.natCast_eq_natCast_iff]
    intro hmod
    have h2 : (1 : ℕ) % 3 = 2 % 3 := hmod
    norm_num at h2
  have h3q : legendreSym 3 (q : ℤ) = -1 := by
    have hpow : ((legendreSym 3 (q : ℤ) : ℤ) : ZMod 3) = ((q : ℤ) : ZMod 3) ^ (3 / 2) :=
      legendreSym.eq_pow 3 (q : ℤ)
    rw [hq2', show (3 : ℕ) / 2 = 1 by norm_num, pow_one] at hpow
    rcases legendreSym.eq_one_or_neg_one (p := 3) hq0 with h | h
    · rw [h, Int.cast_one] at hpow
      exact absurd hpow h12
    · exact h
  have hrec : legendreSym q ((3 : ℕ) : ℤ) = -legendreSym 3 (q : ℤ) :=
    legendreSym.quadratic_reciprocity_three_mod_four (by norm_num) hq4
  rw [h3q] at hrec
  norm_num at hrec
  exact hrec

theorem OMA.solution : OMA.R_oeis_a093328_R1_H2_R1_H2_R1.H1 := by
  intro n k p hp hp5 _hp8 _hk hp12 hqprime h
  set q := 2 * p + 1 with hq_def
  haveI : Fact q.Prime := ⟨hqprime⟩
  haveI : NeZero q := ⟨by omega⟩
  have hq4 : q % 4 = 3 := by omega
  have hq8 : q % 8 = 7 := by omega
  have hq3 : q % 3 = 2 := by omega
  have hqodd : q % 2 = 1 := by omega
  have hq2 : q ≠ 2 := by omega
  have hq23 : 23 ≤ q := by omega
  have hls1 : legendreSym q (-1) = -1 := aux_ls_neg_one hq2 hq4
  have hls2 : legendreSym q 2 = 1 := aux_ls_two hq2 hq8 hqodd
  have hls3 : legendreSym q 3 = 1 := aux_ls_three hq4 hq3
  have hls6 : legendreSym q 6 = 1 := by
    simpa [hls2, hls3] using legendreSym.mul q 2 3
  have hls_n2 : legendreSym q (-2) = -1 := by
    simpa [hls1, hls2] using legendreSym.mul q (-1) 2
  have hls_n6 : legendreSym q (-6) = -1 := by
    simpa [hls1, hls6] using legendreSym.mul q (-1) 6
  have h20 : (2 : ZMod q) ≠ 0 := by
    rw [show (2 : ZMod q) = ((2 : ℕ) : ZMod q) by norm_cast]
    exact aux_natCast_ne_zero hq23 (by norm_num) (by omega)
  have hns1 : ¬ IsSquare (-1 : ZMod q) := by
    have ha0 : ((-1 : ℤ) : ZMod q) ≠ 0 := by
      rw [Int.cast_neg, Int.cast_one]
      exact neg_ne_zero.mpr one_ne_zero
    have hh := aux_not_isSquare ha0 hls1
    rwa [Int.cast_neg, Int.cast_one] at hh
  have hns2 : ¬ IsSquare (-2 : ZMod q) := by
    have ha0 : ((-2 : ℤ) : ZMod q) ≠ 0 := by
      rw [show ((-2 : ℤ) : ZMod q) = -((2 : ℕ) : ZMod q) by norm_cast]
      exact neg_ne_zero.mpr (aux_natCast_ne_zero hq23 (by norm_num) (by omega))
    have hh := aux_not_isSquare ha0 hls_n2
    rwa [show ((-2 : ℤ) : ZMod q) = (-2 : ZMod q) by norm_cast] at hh
  have hns6 : ¬ IsSquare (-6 : ZMod q) := by
    have h60 : ((6 : ℕ) : ZMod q) ≠ 0 :=
      aux_natCast_ne_zero hq23 (by norm_num) (by omega)
    have ha0 : ((-6 : ℤ) : ZMod q) ≠ 0 := by
      rw [show ((-6 : ℤ) : ZMod q) = -((6 : ℕ) : ZMod q) by norm_cast]
      exact neg_ne_zero.mpr h60
    have hh := aux_not_isSquare ha0 hls_n6
    rwa [show ((-6 : ℤ) : ZMod q) = (-6 : ZMod q) by norm_cast] at hh
  have hcast : (k : ZMod q) ^ p = 2 * (n : ZMod q) ^ 2 + 3 := by
    have hc := congrArg (fun m : ℕ => (m : ZMod q)) h
    push_cast at hc
    exact hc
  by_cases hK : (k : ZMod q) = 0
  · rw [hK, zero_pow (show p ≠ 0 by omega)] at hcast
    apply hns6
    refine ⟨2 * (n : ZMod q), ?_⟩
    linear_combination 2 * hcast
  · have hferm : (k : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hK
    have hsq1 : ((k : ZMod q) ^ p) ^ 2 = 1 := by
      have hqp : p * 2 = q - 1 := by omega
      rw [← pow_mul, hqp]
      exact hferm
    rcases sq_eq_one_iff.mp hsq1 with h1 | h1
    · rw [h1] at hcast
      apply hns1
      refine ⟨(n : ZMod q), ?_⟩
      have h3 : 2 * (n : ZMod q) ^ 2 = -2 := by linear_combination -hcast
      have h4 : (n : ZMod q) ^ 2 = -1 := by
        apply mul_left_cancel₀ (a := (2 : ZMod q)) h20
        rw [h3]
        ring
      rw [pow_two] at h4
      exact h4.symm
    · rw [h1] at hcast
      apply hns2
      refine ⟨(n : ZMod q), ?_⟩
      have h3 : 2 * (n : ZMod q) ^ 2 = -4 := by linear_combination -hcast
      have h4 : (n : ZMod q) ^ 2 = -2 := by
        apply mul_left_cancel₀ (a := (2 : ZMod q)) h20
        rw [h3]
        ring
      rw [pow_two] at h4
      exact h4.symm
