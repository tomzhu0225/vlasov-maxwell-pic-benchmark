import CertifiedFiniteWindow

/- The signed multispecies comparison only needs support of each distribution along
   causal characteristics and the classical Maxwell equations on the finite slab. -/
noncomputable section
open OAI.RVM MeasureTheory Set CertifiedExteriorReference CertifiedFiniteWindow

namespace PlasmaBench.Signed

variable {ι : Type*}

def current [Fintype ι] (distribution : ι → ℝ → Vec → Vec → ℝ) (velocity : ι → Vec → Vec)
    (charge : ι → ℝ) (t : ℝ) (x : Vec) : Vec :=
  ∑ s, charge s • ∫ v : Vec, distribution s t x v • velocity s v

def CausalSupport (distribution : ι → ℝ → Vec → Vec → ℝ) (R T : ℝ) : Prop :=
  ∀ s t, t ∈ Icc 0 T → ∀ x v, distribution s t x v ≠ 0 →
    ∃ x₀ : Vec, ‖x₀‖ ≤ R ∧ ‖x - x₀‖ ≤ t

theorem zero_outside {distribution : ι → ℝ → Vec → Vec → ℝ} {R T : ℝ}
    (support : CausalSupport distribution R T)
    {t : ℝ} (time : t ∈ Icc 0 T) {x : Vec} (outside : R + t < ‖x‖) (s : ι) (v : Vec) :
    distribution s t x v = 0 := by
  by_contra h
  obtain ⟨x₀, hx₀, hx⟩ := support s t time x v h
  have hnorm : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
         _ ≤ _ := norm_add_le _ _
  linarith

theorem signed_current_zero [Fintype ι] {distribution : ι → ℝ → Vec → Vec → ℝ} {R T : ℝ}
    (support : CausalSupport distribution R T) (velocity : ι → Vec → Vec) (charge : ι → ℝ)
    {t : ℝ} (time : t ∈ Icc 0 T) {x : Vec} (outside : R + t < ‖x‖) :
    current distribution velocity charge t x = 0 := by
  simp [current, zero_outside support time outside]

theorem exterior_comparison [Fintype ι] {distribution : ι → ℝ → Vec → Vec → ℝ}
    {velocity : ι → Vec → Vec} {charge : ι → ℝ} {R T : ℝ}
    (support : CausalSupport distribution R T) {physical reference : Electromagnetic}
    (physicalMaxwell : RegularOn physical T) (referenceMaxwell : RegularOn reference T)
    (time : 0 ≤ T)
    (initialE : ∀ x, physical.E (0, x) = reference.E (0, x))
    (initialB : ∀ x, physical.B (0, x) = reference.B (0, x))
    (sources : ∀ t ∈ Icc 0 T, ∀ x, physical.J (t, x) = current distribution velocity charge t x)
    (referenceSupport : ∀ t ∈ Icc 0 T, ∀ x : Vec, R + t < ‖x‖ → reference.J (t, x) = 0)
    {probe : Vec} (outside : R + T < ‖probe‖) :
    physical.E (T, probe) = reference.E (T, probe) ∧
      physical.B (T, probe) = reference.B (T, probe) := by
  apply exterior_agreement physicalMaxwell referenceMaxwell time initialE initialB _ outside
  intro t ht x hx
  rw [sources t ht x, signed_current_zero support velocity charge ht hx, referenceSupport t ht x hx]

theorem counterstreams_antipodal (value : Vec → ℝ) (odd : ∀ x, value (-x) = -value x)
    (x d : Vec) :
    (value (-x - d) - value (-x + d)) / 2 = (value (x - d) - value (x + d)) / 2 ∧
    (value (-x - d) + value (-x + d)) / 2 = -((value (x - d) + value (x + d)) / 2) := by
  have a : -x - d = -(x + d) := by abel
  have b : -x + d = -(x - d) := by abel
  rw [a, b, odd, odd]
  constructor <;> ring

end PlasmaBench.Signed

#print axioms PlasmaBench.Signed.zero_outside
#print axioms PlasmaBench.Signed.signed_current_zero
#print axioms PlasmaBench.Signed.exterior_comparison
#print axioms PlasmaBench.Signed.counterstreams_antipodal
