import OAI.Analysis.VlasovMaxwell.Retarded.RetardedPhaseDomain

open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace PlasmaOccupancy

/-- Measured amount above a density level, with phase volume as the integration measure. -/
def excess {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (g : Z → ℝ) (level : ℝ) : ℝ :=
  ∫ z, max (g z - level) 0 ∂μ

/-- This formulation also applies on a periodic cell when the characteristic
    map preserves its phase integral. The observable may be nonlinear in f. -/
theorem transported_observable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (g₀ g : Z → ℝ) (flow : Z → Z) (Φ : ℝ → ℝ)
    (transport : ∀ z, g (flow z) = g₀ z)
    (preserve : ∀ G : Z → ℝ, (∫ z, G (flow z) ∂μ) = ∫ z, G z ∂μ) :
    (∫ z, Φ (g z) ∂μ) = ∫ z, Φ (g₀ z) ∂μ := by
  rw [← preserve (fun z => Φ (g z))]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun z => congrArg Φ (transport z)))

/-- A one-sided initial preparation error adds at most its mass to every
    excess budget, irrespective of the fields later driving the species. -/
theorem initial_excess_slack {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (f g : Z → ℝ) (l : ℝ)
    (hf : Integrable (fun z => max (f z-l) 0) μ)
    (hg : Integrable (fun z => max (g z-l) 0) μ)
    (herr : Integrable (fun z => max (f z-g z) 0) μ) :
    excess μ f l ≤ excess μ g l + ∫ z, max (f z-g z) 0 ∂μ := by
  unfold excess
  rw [← integral_add hg herr]
  apply integral_mono hf (hg.add herr)
  intro z
  change max (f z-l) 0 ≤ max (g z-l) 0 + max (f z-g z) 0
  apply max_le
  · linarith [le_max_left (g z-l) 0, le_max_left (f z-g z) 0]
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)

/-- For a time-slab Lorentz flow, the imported characteristic identity and
    phase change of variables discharge both hypotheses. -/
theorem rvm_excess_conserved {E B : OAI.RVM.Field} {T t : ℝ}
    (F : OAI.RVM.PhaseFlowOn E B T) {f : OAI.RVM.Particle}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ : Set OAI.RVM.Phase)))
    (heq : OAI.RVM.VlasovOn f E B T) (ht : t ∈ Icc 0 T) (level : ℝ) :
    excess volume (fun z => f (t,z)) level = excess volume (fun z => f (0,z)) level :=
  transported_observable volume _ _ _ (fun y => max (y - level) 0)
    (F.transport hf heq ht) (fun G => F.integral_comp ht G)

/-- Arbitrarily chosen unions of diagnostic cells are allowed. -/
theorem mass_cap {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (g : Z → ℝ)
    (S : Set Z) (level : ℝ) (hvol : μ S ≠ ⊤) (hg : IntegrableOn g S μ)
    (hex : Integrable (fun z => max (g z - level) 0) μ) :
    (∫ z in S, g z ∂μ) ≤ level * (μ S).toReal + excess μ g level := by
  have hc : IntegrableOn (fun _ : Z => level) S μ := integrableOn_const hvol
  calc
    _ ≤ ∫ z in S, level + max (g z - level) 0 ∂μ :=
      integral_mono hg (hc.add hex.integrableOn) (fun z => by linarith [le_max_left (g z-level) 0])
    _ = level * (μ S).toReal + ∫ z in S, max (g z - level) 0 ∂μ := by
      rw [integral_add hc hex.integrableOn, setIntegral_const]
      simp [Measure.real, mul_comm]
    _ ≤ _ := by
      apply add_le_add le_rfl
      exact setIntegral_le_integral hex (Filter.Eventually.of_forall fun z => le_max_right _ _)

theorem rvm_mass_cap {E B : OAI.RVM.Field} {T t : ℝ} (F : OAI.RVM.PhaseFlowOn E B T)
    {f : OAI.RVM.Particle} (hf : ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ : Set OAI.RVM.Phase)))
    (heq : OAI.RVM.VlasovOn f E B T) (ht : t ∈ Icc 0 T) (S : Set OAI.RVM.Phase)
    (level : ℝ) (hvol : volume S ≠ ⊤) (hg : IntegrableOn (fun z => f (t,z)) S)
    (hex : Integrable (fun z => max (f (t,z)-level) 0)) :
    (∫ z in S, f (t,z)) ≤ level * (volume S).toReal + excess volume (fun z => f (0,z)) level := by
  rw [← rvm_excess_conserved F hf heq ht level]
  exact mass_cap volume _ S level hvol hg hex

#print axioms rvm_mass_cap
#print axioms initial_excess_slack

/-- At most N occupied bins carry unit mass, so the top-N prefix has mass
    one. The flat prefix law is attained by placing one equal marker in
    each of N distinct equal-volume bins. The chord hypothesis follows
    from concavity of the initial mass cap and C(0)=0. -/
theorem marker_floor_sharp (N : ℕ) (hN : 0 < N) (C : ℕ → ℝ)
    (hmono : Monotone C) (hcap : C N ≤ 1)
    (hchord : ∀ k ≤ N, (k : ℝ) / N * C N ≤ C k) :
    (∀ (reported : ℕ → ℝ), reported N = 1 →
      ∃ k, 1 - C N ≤ reported k - C k) ∧
    (∀ k : ℕ, min ((k : ℝ) / N) 1 - C k ≤ 1 - C N) ∧
    min ((N : ℝ) / N) 1 - C N = 1 - C N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun reported hp => ⟨N, by rw [hp]⟩, ?_, by simp [hn.ne']⟩
  intro k
  by_cases h : k ≤ N
  · have ht : (k : ℝ) / N ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast h)
    rw [min_eq_left ht]
    have hh := hchord k h
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hcap)]
  · have ht : 1 ≤ (k : ℝ) / N := (one_le_div hn).mpr (by exact_mod_cast (Nat.le_of_not_ge h))
    rw [min_eq_right ht]
    linarith [hmono (Nat.le_of_not_ge h)]

#print axioms marker_floor_sharp

/-- After taking level sets the two benchmark capacities reduce to scalar
    polynomial integrals. These equalities hold for any upper endpoint. -/
theorem stream_profile (s : ℝ) :
    (∫ x in (0:ℝ)..s, 35/16*(1-x^2)^3) =
    (35*s-35*s^3+21*s^5-5*s^7)/16 := by
  have h (x : ℝ) : HasDerivAt (fun y : ℝ => (35*y-35*y^3+21*y^5-5*y^7)/16)
      (35/16*(1-x^2)^3) x := by
    have d := hasDerivAt_id x
    convert (((((d.const_mul 35).sub ((d.pow 3).const_mul 35)).add
      ((d.pow 5).const_mul 21)).sub ((d.pow 7).const_mul 5)).div_const 16) using 1
    all_goals first | rfl | (dsimp; ring)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((by fun_prop : Continuous (fun x : ℝ => 35/16*(1-x^2)^3)).intervalIntegrable 0 s)

theorem cloud_profile (s : ℝ) :
    (∫ x in (0:ℝ)..s, 60*x^2*(1-x)^3) =
    20*s^3-45*s^4+36*s^5-10*s^6 := by
  have h (x : ℝ) : HasDerivAt (fun y : ℝ => 20*y^3-45*y^4+36*y^5-10*y^6)
      (60*x^2*(1-x)^3) x := by
    have d := hasDerivAt_id x
    convert (((((d.pow 3).const_mul 20).sub ((d.pow 4).const_mul 45)).add
      ((d.pow 5).const_mul 36)).sub ((d.pow 6).const_mul 10)) using 1
    all_goals first | rfl | (dsimp; ring)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((by fun_prop : Continuous (fun x : ℝ => 60*x^2*(1-x)^3)).intervalIntegrable 0 s)

#print axioms stream_profile
#print axioms cloud_profile
end PlasmaOccupancy
