import PhaseOccupancy

open MeasureTheory Set
open scoped ContDiff BigOperators
noncomputable section

namespace PlasmaOccupancyExt

/-- Exact radial primitive for the 1D2V Weibel compact elliptical disk
    f0(x,px,py) = (4 / (pi * L * wx * wy)) * (1 - r^2)_+^3. -/
theorem weibel_profile (s : ℝ) :
    (∫ t in (0 : ℝ)..s, 4 * (1 - t) ^ 3) = 1 - (1 - s) ^ 4 := by
  have h (x : ℝ) : HasDerivAt (fun y : ℝ => 1 - (1 - y) ^ 4) (4 * (1 - x) ^ 3) x := by
    have d : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
    convert (d.pow 4).const_sub 1 using 1
    ring
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((by fun_prop : Continuous (fun x : ℝ => 4 * (1 - x) ^ 3)).intervalIntegrable 0 s)

/-- Exact radial capacity primitive for a 2D thermal Maxwellian (e.g. uniform-in-space
    1D2V Gaussian momentum distribution). -/
theorem maxwellian_2d_profile (s : ℝ) :
    (∫ t in (0 : ℝ)..s, Real.exp (-t)) = 1 - Real.exp (-s) := by
  have h (x : ℝ) : HasDerivAt (fun y : ℝ => 1 - Real.exp (-y)) (Real.exp (-x)) x := by
    have d : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id' x).neg
    convert d.exp.const_sub 1 using 1
    ring
  simp [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-x))).intervalIntegrable 0 s)]

/-- Exact radial capacity primitive for a 4D Gaussian phase-space distribution (2D2V). -/
theorem gaussian_4d_profile (s : ℝ) :
    (∫ t in (0 : ℝ)..s, t * Real.exp (-t)) = 1 - (1 + s) * Real.exp (-s) := by
  have h (x : ℝ) :
      HasDerivAt (fun y : ℝ => 1 - (1 + y) * Real.exp (-y)) (x * Real.exp (-x)) x := by
    have d1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id' x).const_add 1
    have d2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      convert ((hasDerivAt_id' x).neg).exp using 1; dsimp; ring
    convert (d1.mul d2).const_sub 1 using 1
    ring
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((by fun_prop : Continuous (fun x : ℝ => x * Real.exp (-x))).intervalIntegrable 0 s)

/-- Exact radial capacity primitive for a 6D Gaussian relativistic particle beam in R^6. -/
theorem gaussian_6d_profile (s : ℝ) :
    (∫ t in (0 : ℝ)..s, (1 / 2 : ℝ) * t ^ 2 * Real.exp (-t)) =
      1 - (1 + s + s ^ 2 / 2) * Real.exp (-s) := by
  have h (x : ℝ) :
      HasDerivAt (fun y : ℝ => 1 - (1 + y + y ^ 2 / 2) * Real.exp (-y))
        ((1 / 2 : ℝ) * x ^ 2 * Real.exp (-x)) x := by
    have d1 : HasDerivAt (fun y : ℝ => 1 + y + y ^ 2 / 2) (1 + x) x := by
      have ha : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id' x).const_add 1
      have hb : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        convert ((hasDerivAt_id' x).pow 2).div_const 2 using 1; ring
      exact ha.add hb
    have d2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      convert ((hasDerivAt_id' x).neg).exp using 1; dsimp; ring
    convert (d1.mul d2).const_sub 1 using 1
    ring
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((by fun_prop : Continuous (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2 * Real.exp (-x))).intervalIntegrable 0 s)

/-- Exact unnormalized 2D relativistic Maxwell-Juttner superlevel-set integral
    for Lorentz factor g in [1, Gamma] and inverse temperature alpha = m c^2 / (k_B T). -/
theorem maxwell_juttner_2d_profile (α Γ : ℝ) (_hα : α ≠ 0) :
    (∫ g in (1 : ℝ)..Γ, α ^ 2 * g * Real.exp (-α * g)) =
      (1 + α) * Real.exp (-α) - (1 + α * Γ) * Real.exp (-α * Γ) := by
  have h (x : ℝ) :
      HasDerivAt (fun y : ℝ => -(1 + α * y) * Real.exp (-α * y))
        (α ^ 2 * x * Real.exp (-α * x)) x := by
    have d1 : HasDerivAt (fun y : ℝ => -(1 + α * y)) (-α) x := by
      convert (((hasDerivAt_id' x).const_mul α).const_add 1).neg using 1; ring
    have d2 : HasDerivAt (fun y : ℝ => Real.exp (-α * y)) (-α * Real.exp (-α * x)) x := by
      convert ((hasDerivAt_id' x).const_mul (-α)).exp using 1; ring
    convert d1.mul d2 using 1
    ring
  have hcont : Continuous (fun x : ℝ => α ^ 2 * x * Real.exp (-α * x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (hcont.intervalIntegrable 1 Γ)]
  simp only [mul_one]
  ring

/-- Normalized 2D relativistic Maxwell-Juttner capacity C(V) for rest or Lorentz-boosted
    beams (Gamma = sqrt(1 + V / (pi * gamma_b * L))). -/
theorem maxwell_juttner_2d_cap (α Γ : ℝ) (hα : 0 < α) :
    (∫ g in (1 : ℝ)..Γ, (α ^ 2 / ((1 + α) * Real.exp (-α))) * g * Real.exp (-α * g)) =
      1 - (1 + α * Γ) / (1 + α) * Real.exp (-α * (Γ - 1)) := by
  have hpos : (1 + α) * Real.exp (-α) ≠ 0 := by positivity
  have hrew : (fun g : ℝ => (α ^ 2 / ((1 + α) * Real.exp (-α))) * g * Real.exp (-α * g)) =
      (fun g : ℝ => ((1 + α) * Real.exp (-α))⁻¹ * (α ^ 2 * g * Real.exp (-α * g))) := by
    funext g; ring
  rw [hrew, intervalIntegral.integral_const_mul, maxwell_juttner_2d_profile α Γ hα.ne']
  have hexp : Real.exp (-α * Γ) = Real.exp (-α) * Real.exp (-α * (Γ - 1)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  field_simp [hpos, (by linarith : (1 : ℝ) + α ≠ 0), (Real.exp_pos (-α)).ne']


/-- General concavity/chord lemma: for any continuous nonnegative antitone profile density
    psi on [0, infinity), F(x) = integral_0^x psi is monotone and satisfies the chord
    inequality (a / b) * F(b) <= F(a) for all 0 <= a <= b. -/
theorem integral_chord_of_antitone (ψ : ℝ → ℝ) (hcont : Continuous ψ)
    (hanti : AntitoneOn ψ (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * (∫ t in (0 : ℝ)..b, ψ t) ≤ b * (∫ t in (0 : ℝ)..a, ψ t) := by
  have hi0a : IntervalIntegrable ψ volume 0 a := hcont.intervalIntegrable 0 a
  have hiab : IntervalIntegrable ψ volume a b := hcont.intervalIntegrable a b
  have hsplit : (∫ t in (0 : ℝ)..b, ψ t) = (∫ t in (0 : ℝ)..a, ψ t) + ∫ t in a..b, ψ t :=
    (intervalIntegral.integral_add_adjacent_intervals hi0a hiab).symm
  rw [hsplit]
  have hlower : a * ψ a ≤ ∫ t in (0 : ℝ)..a, ψ t := by
    have h1 : (∫ _ in (0 : ℝ)..a, ψ a) ≤ ∫ t in (0 : ℝ)..a, ψ t :=
      intervalIntegral.integral_mono_on ha (intervalIntegrable_const) hi0a
        (fun t ht => hanti ht.1 ha ht.2)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
  have hupper : (∫ t in a..b, ψ t) ≤ (b - a) * ψ a := by
    have h2 : (∫ t in a..b, ψ t) ≤ ∫ _ in a..b, ψ a :=
      intervalIntegral.integral_mono_on hab hiab (intervalIntegrable_const)
        (fun t ht => hanti ha (le_trans ha ht.1) ht.1)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h2
  nlinarith

/-- Unified instantiation of `PlasmaOccupancy.marker_floor_sharp` for any capacity
    C(k) = integral_0^(k*v) psi(t) dt generated by a continuous nonnegative antitone
    density psi whose total integral is bounded by 1. -/
theorem marker_floor_from_antitone_density (ψ : ℝ → ℝ) (hcont : Continuous ψ)
    (hnonneg : ∀ t ≥ 0, 0 ≤ ψ t) (hanti : AntitoneOn ψ (Ici 0))
    (v : ℝ) (hv : 0 ≤ v) (N : ℕ) (hN : 0 < N)
    (C : ℕ → ℝ) (hC : ∀ k, C k = ∫ t in (0 : ℝ)..(k : ℝ) * v, ψ t)
    (hcap : C N ≤ 1) :
    (∀ (reported : ℕ → ℝ), reported N = 1 → ∃ k, 1 - C N ≤ reported k - C k) ∧
    (∀ k : ℕ, min ((k : ℝ) / N) 1 - C k ≤ 1 - C N) ∧
    min ((N : ℝ) / N) 1 - C N = 1 - C N := by
  have hmono : Monotone C := by
    intro i j hij
    have hi : 0 ≤ (i : ℝ) * v := by positivity
    have hle : (i : ℝ) * v ≤ (j : ℝ) * v := mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hv
    have hi1 : IntervalIntegrable ψ volume 0 ((i : ℝ) * v) := hcont.intervalIntegrable _ _
    have hi2 : IntervalIntegrable ψ volume ((i : ℝ) * v) ((j : ℝ) * v) := hcont.intervalIntegrable _ _
    have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hnn : 0 ≤ ∫ t in ((i : ℝ) * v)..((j : ℝ) * v), ψ t :=
      intervalIntegral.integral_nonneg hle (fun t ht => hnonneg t (le_trans hi ht.1))
    rw [hC i, hC j]; linarith
  have hchord : ∀ k ≤ N, (k : ℝ) / N * C N ≤ C k := by
    intro k hk
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hka : 0 ≤ (k : ℝ) * v := by positivity
    have hkb : (k : ℝ) * v ≤ (N : ℝ) * v := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hv
    have hch := integral_chord_of_antitone ψ hcont hanti hka hkb
    rw [hC k, hC N]
    by_cases hv0 : v = 0
    · subst hv0; simp
    · have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
      have hmul : (k : ℝ) * (∫ t in (0 : ℝ)..(N : ℝ) * v, ψ t) ≤
          (N : ℝ) * (∫ t in (0 : ℝ)..(k : ℝ) * v, ψ t) := by
        nlinarith [hch, hvpos]
      rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
      linarith
  exact PlasmaOccupancy.marker_floor_sharp N hN C hmono hcap hchord


/-- Exact integral of the truncated Weibel profile density 4 * (max (1 - t) 0)^3. -/
theorem weibel_cap_integral (w : ℝ) (hw : 0 ≤ w) :
    (∫ t in (0 : ℝ)..w, 4 * (max (1 - t) 0) ^ 3) = 1 - (1 - min 1 w) ^ 4 := by
  have hcont : Continuous (fun t : ℝ => 4 * (max (1 - t) 0) ^ 3) := by fun_prop
  by_cases h1 : w ≤ 1
  · rw [min_eq_right h1]
    have heq : EqOn (fun t : ℝ => 4 * (max (1 - t) 0) ^ 3) (fun t : ℝ => 4 * (1 - t) ^ 3) (uIcc 0 w) := by
      intro t ht
      rw [uIcc_of_le hw] at ht
      have : 0 ≤ 1 - t := by linarith [ht.2, h1]
      simp [max_eq_left this]
    rw [intervalIntegral.integral_congr heq, weibel_profile]
  · push Not at h1
    rw [min_eq_left h1.le]
    have hi1 : IntervalIntegrable (fun t : ℝ => 4 * (max (1 - t) 0) ^ 3) volume 0 1 :=
      hcont.intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t : ℝ => 4 * (max (1 - t) 0) ^ 3) volume 1 w :=
      hcont.intervalIntegrable 1 w
    have hsp := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    rw [hsp]
    have heq1 : EqOn (fun t : ℝ => 4 * (max (1 - t) 0) ^ 3) (fun t : ℝ => 4 * (1 - t) ^ 3) (uIcc 0 1) := by
      intro t ht
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      simp [max_eq_left (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t)]
    have heq2 : EqOn (fun t : ℝ => 4 * (max (1 - t) 0) ^ 3) (fun _ => (0 : ℝ)) (uIcc 1 w) := by
      intro t ht
      rw [uIcc_of_le h1.le] at ht
      simp [max_eq_right (by linarith [ht.1] : 1 - t ≤ (0 : ℝ))]
    rw [intervalIntegral.integral_congr heq1, weibel_profile 1,
        intervalIntegral.integral_congr heq2, intervalIntegral.integral_zero]
    ring

/-- Sharp marker floor theorem instantiated for the 1D2V Weibel compact elliptical disk. -/
theorem weibel_marker_floor_sharp (v : ℝ) (hv : 0 ≤ v) (N : ℕ) (hN : 0 < N) :
    let C : ℕ → ℝ := fun k => 1 - (1 - min 1 ((k : ℝ) * v)) ^ 4
    (∀ (reported : ℕ → ℝ), reported N = 1 → ∃ k, 1 - C N ≤ reported k - C k) ∧
    (∀ k : ℕ, min ((k : ℝ) / N) 1 - C k ≤ 1 - C N) ∧
    min ((N : ℝ) / N) 1 - C N = 1 - C N := by
  let ψ : ℝ → ℝ := fun t => 4 * (max (1 - t) 0) ^ 3
  have hcont : Continuous ψ := by fun_prop
  have hnn : ∀ t ≥ 0, 0 ≤ ψ t := fun t _ => by dsimp [ψ]; positivity
  have hanti : AntitoneOn ψ (Ici 0) := by
    intro a _ b _ hab
    dsimp [ψ]
    have hle : max (1 - b) 0 ≤ max (1 - a) 0 := max_le_max_right 0 (by linarith)
    have h0 : 0 ≤ max (1 - b) 0 := le_max_right _ _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle 3) (by norm_num)
  have hcapN : 1 - (1 - min 1 ((N : ℝ) * v)) ^ 4 ≤ 1 := by
    have h4 : 0 ≤ (1 - min 1 ((N : ℝ) * v)) ^ 4 := by positivity
    linarith
  exact marker_floor_from_antitone_density ψ hcont hnn hanti v hv N hN
    (fun k => 1 - (1 - min 1 ((k : ℝ) * v)) ^ 4)
    (fun k => (weibel_cap_integral ((k : ℝ) * v) (by positivity)).symm)
    hcapN

/-- Sharp marker floor theorem instantiated for the 2D thermal Maxwellian (1 - exp(-k*v)). -/
theorem maxwellian_2d_marker_floor_sharp (v : ℝ) (hv : 0 ≤ v) (N : ℕ) (hN : 0 < N) :
    let C : ℕ → ℝ := fun k => 1 - Real.exp (-((k : ℝ) * v))
    (∀ (reported : ℕ → ℝ), reported N = 1 → ∃ k, 1 - C N ≤ reported k - C k) ∧
    (∀ k : ℕ, min ((k : ℝ) / N) 1 - C k ≤ 1 - C N) ∧
    min ((N : ℝ) / N) 1 - C N = 1 - C N := by
  let ψ : ℝ → ℝ := fun t => Real.exp (-t)
  have hcont : Continuous ψ := by fun_prop
  have hnn : ∀ t ≥ 0, 0 ≤ ψ t := fun t _ => (Real.exp_pos (-t)).le
  have hanti : AntitoneOn ψ (Ici 0) := fun a _ b _ hab =>
    Real.exp_le_exp.mpr (by linarith)
  exact marker_floor_from_antitone_density ψ hcont hnn hanti v hv N hN
    (fun k => 1 - Real.exp (-((k : ℝ) * v)))
    (fun k => (maxwellian_2d_profile ((k : ℝ) * v)).symm)
    (by linarith [Real.exp_pos (-((N : ℝ) * v))])

/-- Volume-parameterized 2D relativistic Maxwell-Juttner capacity integral:
    C_MJ(w) = 1 - ((1 + alpha*sqrt(1+w)) / (1 + alpha)) * exp(-alpha*(sqrt(1+w) - 1)). -/
theorem maxwell_juttner_2d_vol_integral (α w : ℝ) (hα : 0 < α) (hw : 0 ≤ w) :
    (∫ t in (0 : ℝ)..w, (α ^ 2 / (2 * (1 + α))) * Real.exp (-α * (Real.sqrt (1 + t) - 1))) =
      1 - (1 + α * Real.sqrt (1 + w)) / (1 + α) * Real.exp (-α * (Real.sqrt (1 + w) - 1)) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) w,
      HasDerivAt (fun y : ℝ => 1 - (1 + α * Real.sqrt (1 + y)) / (1 + α) *
        Real.exp (-α * (Real.sqrt (1 + y) - 1)))
        ((α ^ 2 / (2 * (1 + α))) * Real.exp (-α * (Real.sqrt (1 + t) - 1))) t := by
    intro t ht
    rw [uIcc_of_le hw] at ht
    have h1t : (0 : ℝ) < 1 + t := by linarith [ht.1]
    have hsq : HasDerivAt (fun y : ℝ => Real.sqrt (1 + y)) (1 / (2 * Real.sqrt (1 + t))) t := by
      have ha : HasDerivAt (fun y : ℝ => 1 + y) 1 t := (hasDerivAt_id' t).const_add 1
      simpa using ha.sqrt h1t.ne'
    have d1 : HasDerivAt (fun y : ℝ => (1 + α * Real.sqrt (1 + y)) / (1 + α))
        (α / (2 * (1 + α) * Real.sqrt (1 + t))) t := by
      have hmul := ((hsq.const_mul α).const_add 1).div_const (1 + α)
      convert hmul using 1
      have hsq_ne : Real.sqrt (1 + t) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
      field_simp [hsq_ne, (by linarith : (1 : ℝ) + α ≠ 0)]
    have d2 : HasDerivAt (fun y : ℝ => Real.exp (-α * (Real.sqrt (1 + y) - 1)))
        ((-α / (2 * Real.sqrt (1 + t))) * Real.exp (-α * (Real.sqrt (1 + t) - 1))) t := by
      have hex := ((hsq.sub_const 1).const_mul (-α)).exp
      convert hex using 1
      have hsq_ne : Real.sqrt (1 + t) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
      field_simp [hsq_ne]
    have dp := (d1.mul d2).const_sub 1
    convert dp using 1
    have hsq_ne : Real.sqrt (1 + t) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
    field_simp [hsq_ne, (by linarith : (1 : ℝ) + α ≠ 0)]
    ring
  have hcont : ContinuousOn (fun t : ℝ => (α ^ 2 / (2 * (1 + α))) *
      Real.exp (-α * (Real.sqrt (1 + t) - 1))) (uIcc 0 w) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  simp [Real.sqrt_one, (by linarith : (1 : ℝ) + α ≠ 0)]


/-- Sharp marker floor theorem instantiated for the 2D relativistic Maxwell-Juttner distribution. -/
theorem maxwell_juttner_2d_marker_floor_sharp (α v : ℝ) (hα : 0 < α) (hv : 0 ≤ v)
    (N : ℕ) (hN : 0 < N) :
    let C : ℕ → ℝ := fun k =>
      1 - (1 + α * Real.sqrt (1 + (k : ℝ) * v)) / (1 + α) *
        Real.exp (-α * (Real.sqrt (1 + (k : ℝ) * v) - 1))
    (∀ (reported : ℕ → ℝ), reported N = 1 → ∃ k, 1 - C N ≤ reported k - C k) ∧
    (∀ k : ℕ, min ((k : ℝ) / N) 1 - C k ≤ 1 - C N) ∧
    min ((N : ℝ) / N) 1 - C N = 1 - C N := by
  let ψ : ℝ → ℝ := fun t => (α ^ 2 / (2 * (1 + α))) * Real.exp (-α * (Real.sqrt (1 + t) - 1))
  have hcont : Continuous ψ := by fun_prop
  have hnn : ∀ t ≥ 0, 0 ≤ ψ t := fun t _ => by dsimp [ψ]; positivity
  have hanti : AntitoneOn ψ (Ici 0) := by
    intro a _ b _ hab
    dsimp [ψ]
    have hsq : Real.sqrt (1 + a) ≤ Real.sqrt (1 + b) := Real.sqrt_le_sqrt (by linarith)
    have hexp : Real.exp (-α * (Real.sqrt (1 + b) - 1)) ≤
        Real.exp (-α * (Real.sqrt (1 + a) - 1)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  exact marker_floor_from_antitone_density ψ hcont hnn hanti v hv N hN
    (fun k => 1 - (1 + α * Real.sqrt (1 + (k : ℝ) * v)) / (1 + α) *
      Real.exp (-α * (Real.sqrt (1 + (k : ℝ) * v) - 1)))
    (fun k => (maxwell_juttner_2d_vol_integral α ((k : ℝ) * v) hα (by positivity)).symm)
    (by
      have hrem : 0 ≤ (1 + α * Real.sqrt (1 + (N : ℝ) * v)) / (1 + α) *
          Real.exp (-α * (Real.sqrt (1 + (N : ℝ) * v) - 1)) := by positivity
      linarith)

/-- Volume-parameterized 6D Gaussian relativistic beam capacity integral via u = t^(1/3). -/
theorem gaussian_6d_vol_integral (w : ℝ) (hw : 0 ≤ w) :
    (∫ t in (0 : ℝ)..w, (1 / 6 : ℝ) * Real.exp (-(t ^ ((1 : ℝ) / 3)))) =
      1 - (1 + w ^ ((1 : ℝ) / 3) + (w ^ ((1 : ℝ) / 3)) ^ 2 / 2) *
        Real.exp (-(w ^ ((1 : ℝ) / 3))) := by
  let u : ℝ := w ^ ((1 : ℝ) / 3)
  have hu : 0 ≤ u := Real.rpow_nonneg hw _
  have hu3 : u ^ 3 = w := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw]
    norm_num
  have hcg : Continuous (fun t : ℝ => (1 / 6 : ℝ) * Real.exp (-(t ^ ((1 : ℝ) / 3)))) :=
    continuous_const.mul (Real.continuous_exp.comp
      ((continuous_id.rpow_const (p := (1 : ℝ) / 3) (fun _ => Or.inr (by norm_num))).neg))
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := u) (f := fun x : ℝ => x ^ 3) (f' := fun x : ℝ => 3 * x ^ 2)
    (g := fun t : ℝ => (1 / 6 : ℝ) * Real.exp (-(t ^ ((1 : ℝ) / 3))))
    (fun x _ => by convert (hasDerivAt_id' x).pow 3 using 1; ring)
    (by fun_prop : Continuous (fun x : ℝ => 3 * x ^ 2)).continuousOn
    hcg
  have h03 : (0 : ℝ) ^ 3 = 0 := by norm_num
  rw [h03, hu3] at hsub
  rw [← hsub]
  have heq : EqOn (fun x : ℝ => ((fun t : ℝ => (1 / 6 : ℝ) * Real.exp (-(t ^ ((1 : ℝ) / 3)))) ∘
      (fun y : ℝ => y ^ 3)) x * (3 * x ^ 2))
      (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2 * Real.exp (-x)) (uIcc 0 u) := by
    intro x hx
    rw [uIcc_of_le hu] at hx
    dsimp only [Function.comp_apply]
    have hcube : (x ^ 3) ^ ((1 : ℝ) / 3) = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1]; norm_num
    rw [hcube]; ring
  rw [intervalIntegral.integral_congr heq, gaussian_6d_profile u]

/-- Sharp marker floor theorem instantiated for the 6D Gaussian relativistic particle beam. -/
theorem gaussian_6d_marker_floor_sharp (v : ℝ) (hv : 0 ≤ v) (N : ℕ) (hN : 0 < N) :
    let C : ℕ → ℝ := fun k =>
      let u := ((k : ℝ) * v) ^ ((1 : ℝ) / 3)
      1 - (1 + u + u ^ 2 / 2) * Real.exp (-u)
    (∀ (reported : ℕ → ℝ), reported N = 1 → ∃ k, 1 - C N ≤ reported k - C k) ∧
    (∀ k : ℕ, min ((k : ℝ) / N) 1 - C k ≤ 1 - C N) ∧
    min ((N : ℝ) / N) 1 - C N = 1 - C N := by
  let ψ : ℝ → ℝ := fun t => (1 / 6 : ℝ) * Real.exp (-(t ^ ((1 : ℝ) / 3)))
  have hcont : Continuous ψ :=
    continuous_const.mul (Real.continuous_exp.comp
      ((continuous_id.rpow_const (p := (1 : ℝ) / 3) (fun _ => Or.inr (by norm_num))).neg))
  have hnn : ∀ t ≥ 0, 0 ≤ ψ t := fun t _ => by dsimp [ψ]; positivity
  have hanti : AntitoneOn ψ (Ici 0) := by
    intro a ha b _ hab
    dsimp [ψ]
    have hr : a ^ ((1 : ℝ) / 3) ≤ b ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow ha hab (by norm_num)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  exact marker_floor_from_antitone_density ψ hcont hnn hanti v hv N hN
    (fun k =>
      let u := ((k : ℝ) * v) ^ ((1 : ℝ) / 3)
      1 - (1 + u + u ^ 2 / 2) * Real.exp (-u))
    (fun k => (gaussian_6d_vol_integral ((k : ℝ) * v) (by positivity)).symm)
    (by
      have hu : 0 ≤ ((N : ℝ) * v) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by positivity) _
      have hrem : 0 ≤ (1 + ((N : ℝ) * v) ^ ((1 : ℝ) / 3) +
          (((N : ℝ) * v) ^ ((1 : ℝ) / 3)) ^ 2 / 2) *
          Real.exp (-(((N : ℝ) * v) ^ ((1 : ℝ) / 3))) := by positivity
      linarith)


/-- Peak-density corollary of `PlasmaOccupancy.rvm_mass_cap`: if an initial Vlasov-Maxwell
    distribution satisfies `f(0, z) <= M` everywhere (e.g. peak of a Gaussian or
    Maxwell-Juttner distribution), then for every measurable set `S` and time `t in [0, T]`,
    the transported mass in `S` is at most `M * vol(S)`. -/
theorem rvm_peak_density_cap {E B : OAI.RVM.Field} {T t : ℝ} (F : OAI.RVM.PhaseFlowOn E B T)
    {f : OAI.RVM.Particle} (hf : ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ : Set OAI.RVM.Phase)))
    (heq : OAI.RVM.VlasovOn f E B T) (ht : t ∈ Icc 0 T) (S : Set OAI.RVM.Phase)
    (M : ℝ) (hvol : volume S ≠ ⊤) (hg : IntegrableOn (fun z => f (t, z)) S)
    (hex : Integrable (fun z => max (f (t, z) - M) 0))
    (hpeak : ∀ z, f (0, z) ≤ M) :
    (∫ z in S, f (t, z)) ≤ M * (volume S).toReal := by
  have hcap := PlasmaOccupancy.rvm_mass_cap F hf heq ht S M hvol hg hex
  have hzero : PlasmaOccupancy.excess volume (fun z => f (0, z)) M = 0 := by
    unfold PlasmaOccupancy.excess
    have hz : (fun z => max (f (0, z) - M) 0) = fun _ => (0 : ℝ) := by
      funext z; exact max_eq_right (sub_nonpos.mpr (hpeak z))
    rw [hz, integral_zero]
  linarith

/-- Soundness of piecewise-constant upper envelopes plus tail mass (formalizing
    `score_histogram.py::limits_from_envelope` directly on OpenAI's RVM PhaseFlowOn):
    if `f(0, z)` is bounded pointwise by `U_j` on each measurable cell `A_j` and has
    total tail excess outside `Union A_j` at most `tail`, then at every time `t in [0, T]`
    and density level `lam`, any measurable region `S` satisfies
      `int_S f(t, z) <= lam * vol(S) + tail + sum_j max(U_j - lam, 0) * vol(A_j)`. -/
theorem rvm_piecewise_envelope_cap {ι : Type*} [Fintype ι]
    {E B : OAI.RVM.Field} {T t : ℝ} (F : OAI.RVM.PhaseFlowOn E B T)
    {f : OAI.RVM.Particle} (hf : ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ : Set OAI.RVM.Phase)))
    (heq : OAI.RVM.VlasovOn f E B T) (ht : t ∈ Icc 0 T) (S : Set OAI.RVM.Phase)
    (lam tail : ℝ) (A : ι → Set OAI.RVM.Phase) (U : ι → ℝ)
    (hvolS : volume S ≠ ⊤) (hg : IntegrableOn (fun z => f (t, z)) S)
    (hext : Integrable (fun z => max (f (t, z) - lam) 0))
    (hex0 : Integrable (fun z => max (f (0, z) - lam) 0))
    (hAmeas : ∀ j, MeasurableSet (A j))
    (hAvol : ∀ j, volume (A j) ≠ ⊤)
    (hcell : ∀ j, ∀ z ∈ A j, f (0, z) ≤ U j)
    (htail : (∫ z in (⋃ j, A j)ᶜ, max (f (0, z) - lam) 0) ≤ tail) :
    (∫ z in S, f (t, z)) ≤
      lam * (volume S).toReal + tail + ∑ j, max (U j - lam) 0 * (volume (A j)).toReal := by
  have hbase := PlasmaOccupancy.rvm_mass_cap F hf heq ht S lam hvolS hg hext
  let Uset : Set OAI.RVM.Phase := ⋃ j, A j
  have hUm : MeasurableSet Uset := MeasurableSet.iUnion hAmeas
  have hsplit : PlasmaOccupancy.excess volume (fun z => f (0, z)) lam =
      (∫ z in Uset, max (f (0, z) - lam) 0) + ∫ z in Usetᶜ, max (f (0, z) - lam) 0 := by
    unfold PlasmaOccupancy.excess
    exact (integral_add_compl hUm hex0).symm
  have hnn : ∀ z, 0 ≤ max (f (0, z) - lam) 0 := fun z => le_max_right _ _
  have hunion : (∫ z in Uset, max (f (0, z) - lam) 0) ≤
      ∑ j, ∫ z in A j, max (f (0, z) - lam) 0 := by
    let g : OAI.RVM.Phase → ℝ := fun z => max (f (0, z) - lam) 0
    have h1 : (∫ z in Uset, g z) = ∫ z, Uset.indicator g z := (integral_indicator hUm).symm
    have h2 : (∑ j, ∫ z in A j, g z) = ∫ z, ∑ j, (A j).indicator g z := by
      rw [integral_finsetSum Finset.univ (fun j _ => hex0.indicator (hAmeas j))]
      exact Finset.sum_congr rfl (fun j _ => (integral_indicator (hAmeas j)).symm)
    rw [h1, h2]
    apply integral_mono (hex0.indicator hUm) (integrable_finsetSum Finset.univ (fun j _ => hex0.indicator (hAmeas j)))
    intro z
    by_cases hz : z ∈ Uset
    · rw [Set.indicator_of_mem hz]
      obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hz
      calc g z = (A j₀).indicator g z := (Set.indicator_of_mem hj₀ g).symm
        _ ≤ ∑ j, (A j).indicator g z :=
          Finset.single_le_sum (fun j _ => Set.indicator_nonneg (fun y _ => hnn y) z) (Finset.mem_univ j₀)
    · rw [Set.indicator_of_notMem hz]
      exact Finset.sum_nonneg (fun j _ => Set.indicator_nonneg (fun y _ => hnn y) z)
  have hsum : (∑ j, ∫ z in A j, max (f (0, z) - lam) 0) ≤
      ∑ j, max (U j - lam) 0 * (volume (A j)).toReal := by
    apply Finset.sum_le_sum
    intro j _
    calc
      (∫ z in A j, max (f (0, z) - lam) 0)
          ≤ ∫ _ in A j, max (U j - lam) 0 := by
        apply setIntegral_mono_on hex0.integrableOn (integrableOn_const (hAvol j)) (hAmeas j)
        intro z hz
        exact max_le_max_right 0 (sub_le_sub_right (hcell j z hz) lam)
      _ = max (U j - lam) 0 * (volume (A j)).toReal := by
        rw [setIntegral_const]; simp [Measure.real, mul_comm]
  linarith

end PlasmaOccupancyExt

#print axioms PlasmaOccupancyExt.weibel_profile
#print axioms PlasmaOccupancyExt.maxwellian_2d_profile
#print axioms PlasmaOccupancyExt.gaussian_4d_profile
#print axioms PlasmaOccupancyExt.gaussian_6d_profile
#print axioms PlasmaOccupancyExt.maxwell_juttner_2d_profile
#print axioms PlasmaOccupancyExt.maxwell_juttner_2d_cap
#print axioms PlasmaOccupancyExt.integral_chord_of_antitone
#print axioms PlasmaOccupancyExt.marker_floor_from_antitone_density
#print axioms PlasmaOccupancyExt.weibel_marker_floor_sharp
#print axioms PlasmaOccupancyExt.maxwellian_2d_marker_floor_sharp
#print axioms PlasmaOccupancyExt.maxwell_juttner_2d_marker_floor_sharp
#print axioms PlasmaOccupancyExt.gaussian_6d_marker_floor_sharp
#print axioms PlasmaOccupancyExt.rvm_peak_density_cap
#print axioms PlasmaOccupancyExt.rvm_piecewise_envelope_cap
