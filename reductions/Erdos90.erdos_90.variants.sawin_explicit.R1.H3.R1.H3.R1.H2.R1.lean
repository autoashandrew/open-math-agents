import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1

-- Reduction Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R1 of step Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2
-- Credit: @autoashandrew

namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1

open NumberField

/- First step: the completed relative Dedekind zeta quotient of a CM field
over its maximal real subfield, normalized by the relative scale and the odd
gamma factor, extends to an entire function, symmetric under s ↦ 1 - s, with
at most exp-quadratic growth in the imaginary direction inside the strip. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
    let F := maximalRealSubfield K
    let d := Module.finrank ℚ F
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ z : ℂ, Λ (1 - z) = Λ z) ∧
      (∀ z : ℂ, 1 < z.re → Λ z =
        ((Real.exp ((Real.log (|(discr K : ℝ)| / |(discr F : ℝ)|) -
          (d : ℝ) * Real.log Real.pi) / 2) : ℂ)) ^ z *
          Complex.Gamma ((z + 1) / 2) ^ d *
          (dedekindZeta K z / dedekindZeta F z)) ∧
      ∃ D B : ℝ, 0 ≤ D ∧ 0 ≤ B ∧
        ∀ z : ℂ, z.re ∈ Set.Ioo (-2 : ℝ) 3 →
          ‖Λ z‖ ≤ D * Real.exp (B * (1 + |z.im|) ^ 2)

/- Second step: from any such continuation, Mellin inversion, the contour
shift across the strip and the Phragmén–Lindelöf principle give the pointwise
bound for the ratio of the Dedekind zeta residues, for every real sigma
strictly above one, before any optimization in sigma. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (Λ : ℂ → ℂ),
    let F := maximalRealSubfield K
    let d := Module.finrank ℚ F
    Differentiable ℂ Λ → (∀ z : ℂ, Λ (1 - z) = Λ z) →
    (∀ z : ℂ, 1 < z.re → Λ z =
      ((Real.exp ((Real.log (|(discr K : ℝ)| / |(discr F : ℝ)|) -
        (d : ℝ) * Real.log Real.pi) / 2) : ℂ)) ^ z *
        Complex.Gamma ((z + 1) / 2) ^ d *
        (dedekindZeta K z / dedekindZeta F z)) →
    (∃ D B : ℝ, 0 ≤ D ∧ 0 ≤ B ∧
      ∀ z : ℂ, z.re ∈ Set.Ioo (-2 : ℝ) 3 →
        ‖Λ z‖ ≤ D * Real.exp (B * (1 + |z.im|) ^ 2)) →
    ∀ σ : ℝ, 1 < σ →
      dedekindZeta_residue K / dedekindZeta_residue F ≤
        2 * (Real.exp ((Real.log (|(discr K : ℝ)| / |(discr F : ℝ)|) -
            (d : ℝ) * Real.log Real.pi) / 2) ^ (σ - 1) *
          (riemannZeta (σ : ℂ)).re ^ d * Real.Gamma ((σ + 1) / 2) ^ d)

/- Third step: pure optimization in the real parameter sigma. Elementary
estimates for the Riemann zeta values and for the real gamma values above
one turn the pointwise bound into the explicit discriminant bound. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
    let F := maximalRealSubfield K
    let d := Module.finrank ℚ F
    (∀ σ : ℝ, 1 < σ →
      dedekindZeta_residue K / dedekindZeta_residue F ≤
        2 * (Real.exp ((Real.log (|(discr K : ℝ)| / |(discr F : ℝ)|) -
            (d : ℝ) * Real.log Real.pi) / 2) ^ (σ - 1) *
          (riemannZeta (σ : ℂ)).re ^ d * Real.Gamma ((σ + 1) / 2) ^ d)) →
    dedekindZeta_residue K ≤ dedekindZeta_residue F *
      (2 * (Real.exp 1 * Real.log (|(discr K : ℝ)| / |(discr F : ℝ)|) /
        (2 * (d : ℝ))) ^ d)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 K _ _ _
  obtain ⟨Λ, hdiff, hsym, hright, hgrowth⟩ := h1 K
  exact h3 K (fun σ hσ => h2 K Λ hdiff hsym hright hgrowth σ hσ)

end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1
