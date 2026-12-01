import OAI.Analysis.VlasovMaxwell.Geometry.Sphere
import OAI.Analysis.VlasovMaxwell.Population.LabelOccupationDurationMass

noncomputable section
open Set MeasureTheory Filter OAI.RVM
open scoped Topology BigOperators ContDiff
namespace CertifiedCausalBox

def cube (a : ℝ) : Set Vec := {x | ∀ i : Fin 3, |x i| ≤ a}

def face (δ a z : ℝ) : ℝ :=
  Real.smoothTransition ((a+z)/δ) * Real.smoothTransition ((a-z)/δ)

def weight (δ a : ℝ) (x : Vec) : ℝ := ∏ i, face δ a (x i)

def moving (δ a v : ℝ) (p : ℝ × Vec) : ℝ := weight δ (a+v*p.1) p.2

theorem cube_closed (a : ℝ) : IsClosed (cube a) := by
  change IsClosed {x : Vec | ∀ i, |x i| ≤ a}
  rw [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le
    ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).continuous.abs) continuous_const

theorem weight_bounds (δ a : ℝ) (x : Vec) : 0 ≤ weight δ a x ∧ weight δ a x ≤ 1 := by
  have lo (i : Fin 3) : 0 ≤ face δ a (x i) :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hi (i : Fin 3) : face δ a (x i) ≤ 1 := by
    unfold face
    exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)
  exact ⟨Finset.prod_nonneg (fun i _ => lo i), Finset.prod_le_one₀ (fun i _ => lo i) (fun i _ => hi i)⟩

theorem weight_one {δ a : ℝ} (hδ : 0 < δ) {x : Vec} (hx : x ∈ cube (a-δ)) :
    weight δ a x = 1 := by
  apply Finset.prod_eq_one
  intro i _
  obtain ⟨hl,hr⟩ := abs_le.mp (hx i)
  unfold face
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith)),mul_one]

theorem weight_zero {δ a : ℝ} (hδ : 0 < δ) {x : Vec} (hx : x ∉ cube a) :
    weight δ a x = 0 := by
  change ¬ ∀ i : Fin 3, |x i| ≤ a at hx
  push Not at hx
  obtain ⟨i,hi⟩ := hx
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  unfold face
  rcases lt_abs.mp hi with hi|hi
  · apply mul_eq_zero_of_right; apply Real.smoothTransition.zero_of_nonpos; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  · apply mul_eq_zero_of_left; apply Real.smoothTransition.zero_of_nonpos; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

theorem weight_order {δ a b : ℝ} (hδ : 0 < δ) {x y : Vec}
    (hab : ∀ i : Fin 3, |y i-x i| ≤ b-a) : weight δ a x ≤ weight δ b y := by
  apply Finset.prod_le_prod₀
  · intro i _; exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · intro i _
    obtain ⟨hl,hr⟩ := abs_le.mp (hab i)
    unfold face
    exact mul_le_mul
      (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hδ.le))
      (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hδ.le))
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem moving_smooth (δ a v : ℝ) : ContDiff ℝ 1 (moving δ a v) := by
  unfold moving weight face
  apply contDiff_prod
  intro i _
  have coord : ContDiff ℝ 1 (fun p : ℝ × Vec => p.2 i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.comp contDiff_snd
  apply ContDiff.mul
  · exact Real.smoothTransition.contDiff.comp (((contDiff_const.add (contDiff_const.mul contDiff_fst)).add coord).div_const _)
  · exact Real.smoothTransition.contDiff.comp (((contDiff_const.add (contDiff_const.mul contDiff_fst)).sub coord).div_const _)

private theorem component_norm (v : Vec) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private theorem line_derivative {g : ℝ × Vec → ℝ} (hg : ContDiff ℝ 1 g) (p d : ℝ × Vec) :
    deriv (fun z : ℝ => g (p+z • d)) 0 = fderiv ℝ g p d := by
  have path : HasDerivAt (fun z : ℝ => p+z • d) d 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add p
  have hd := ((hg.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt (0:ℝ) path
  simpa [Function.comp_def] using hd.deriv

theorem moving_signs {δ a : ℝ} (hδ : 0 < δ) (p : ℝ × Vec) (e : ℝ) (v : Vec) (bound : ‖v‖ ≤ e) :
    0 ≤ fderiv ℝ (moving δ a 1) p (e,v) ∧ fderiv ℝ (moving δ a (-1)) p (e,v) ≤ 0 := by
  have coord (r t : ℝ) (hrt : r ≤ t) (i : Fin 3) :
      |(p.2 i+t*v i)-(p.2 i+r*v i)| ≤ (t-r)*e := by
    rw [show p.2 i+t*v i-(p.2 i+r*v i)=(t-r)*v i by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr hrt)]
    exact mul_le_mul_of_nonneg_left ((component_norm v i).trans bound) (sub_nonneg.mpr hrt)
  constructor
  · rw [← line_derivative (moving_smooth δ a 1) p (e,v)]
    apply Monotone.deriv_nonneg
    intro r t hrt
    apply weight_order hδ
    intro i
    change |(p.2 i+t*v i)-(p.2 i+r*v i)| ≤ (a+1*(p.1+t*e))-(a+1*(p.1+r*e))
    linarith [coord r t hrt i]
  · rw [← line_derivative (moving_smooth δ a (-1)) p (e,v)]
    apply Antitone.deriv_nonpos
    intro r t hrt
    apply weight_order hδ
    intro i
    change |(p.2 i+r*v i)-(p.2 i+t*v i)| ≤ (a+(-1)*(p.1+r*e))-(a+(-1)*(p.1+t*e))
    rw [abs_sub_comm]
    linarith [coord r t hrt i]

theorem cube_compact (a : ℝ) : IsCompact (cube a) := by
  have h : cube a = (WithLp.toLp 2) '' (Icc (fun _ : Fin 3 => -a) (fun _ => a)) := by
    ext x
    constructor
    · intro hx
      refine ⟨x.ofLp, ⟨fun i => (abs_le.mp (hx i)).1, fun i => (abs_le.mp (hx i)).2⟩, rfl⟩
    · rintro ⟨y,hy,rfl⟩ i
      exact abs_le.mpr ⟨hy.1 i,hy.2 i⟩
  rw [h]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))

def observed (s : Solution) (t a : ℝ) : ℝ := ∫ x in cube a, totalEnergy s (t,x)

def soft (s : Solution) (δ a v t : ℝ) : ℝ := ∫ x : Vec, moving δ a v (t,x)*totalEnergy s (t,x)

private theorem fixed_sandwich {d : Datum} {s : Solution} (hs : Classical d s)
    {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) (a v : ℝ) :
    observed s t (a+v*t-δ) ≤ soft s δ a v t ∧ soft s δ a v t ≤ observed s t (a+v*t) := by
  let e := fun x : Vec => totalEnergy s (t,x)
  have ie : Integrable e := classical_total_energy_integrable hs ht
  have hc : Continuous (fun x : Vec => moving δ a v (t,x)) :=
    (moving_smooth δ a v).continuous.comp (continuous_const.prodMk continuous_id)
  have en (x : Vec) : 0 ≤ e x := classical_total_energy_nonneg hs ht x
  have limit (x : Vec) : ‖moving δ a v (t,x)*e x‖ ≤ e x := by
    have non : 0 ≤ moving δ a v (t,x) := (weight_bounds _ _ _).1
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg non,abs_of_nonneg (en x)]
    exact mul_le_of_le_one_left (en x) (weight_bounds _ _ _).2
  have iw : Integrable (fun x : Vec => moving δ a v (t,x)*e x) :=
    ie.mono' (hc.aestronglyMeasurable.mul ie.aestronglyMeasurable) (Filter.Eventually.of_forall limit)
  have small := (cube_closed (a+v*t-δ)).measurableSet
  have large := (cube_closed (a+v*t)).measurableSet
  change (∫ x in cube (a+v*t-δ), e x) ≤ (∫ x : Vec, moving δ a v (t,x)*e x) ∧
    (∫ x : Vec, moving δ a v (t,x)*e x) ≤ (∫ x in cube (a+v*t), e x)
  rw [← integral_indicator small, ← integral_indicator large]
  constructor
  · apply integral_mono (ie.indicator small) iw
    intro x
    by_cases h : x ∈ cube (a+v*t-δ)
    · have one : moving δ a v (t,x)=1 := weight_one hδ h
      simpa only [indicator_of_mem h,one,one_mul] using (le_rfl : e x ≤ e x)
    · rw [indicator_of_notMem h]; exact mul_nonneg (weight_bounds _ _ _).1 (en x)
  · apply integral_mono iw (ie.indicator large)
    intro x
    by_cases h : x ∈ cube (a+v*t)
    · rw [indicator_of_mem h]; exact mul_le_of_le_one_left (en x) (weight_bounds _ _ _).2
    · have zero : moving δ a v (t,x)=0 := weight_zero hδ h
      simpa only [indicator_of_notMem h,zero,zero_mul] using (le_rfl : (0:ℝ) ≤ 0)

private theorem moving_support {T δ : ℝ} (hδ : 0 < δ) (a v : ℝ) :
    ∀ t ∈ Icc 0 T, ∀ x ∉ cube (a+|v| * T), moving δ a v (t,x)=0 := by
  intro t ht x hx
  apply weight_zero hδ
  intro h
  apply hx
  intro i
  calc
    |x i| ≤ a+v*t := h i
    _ ≤ a+|v| * T := add_le_add_right (mul_le_mul (le_abs_self _) ht.2 ht.1 (abs_nonneg _)) _

private theorem soft_continuous {d : Datum} {s : Solution} (hs : Classical d s)
    {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) (a v : ℝ) :
    ContinuousOn (soft s δ a v) (Icc 0 T) := by
  apply continuousOn_integral_uniform_support (cube_compact (a+|v| * T))
    ((moving_smooth δ a v).continuous.continuousOn.mul (classical_total_energy_continuous_slab hs hT))
  intro t ht x hx
  change moving δ a v (t,x)*totalEnergy s (t,x)=0
  rw [moving_support hδ a v t ht x hx,zero_mul]

theorem weighted_energy_derivative {d : Datum} {s : Solution} (hs : Classical d s)
    {T δ : ℝ} (hδ : 0 < δ) (a v : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (soft s δ a v)
      (∫ x : Vec, fderiv ℝ (moving δ a v) (t,x) (totalEnergy s (t,x),totalFlux s (t,x))) t := by
  have core := deriv_moving_energy hs (U := Ioo 0 T) (g := moving δ a v) isOpen_Ioo (fun t h => h.1)
    (K := cube (a+|v| * T)) (cube_compact _) (moving_smooth δ a v).contDiffOn
    (fun u hu x hx => moving_support hδ a v u ⟨hu.1.le,hu.2.le⟩ x hx) ht
  have eq : (∫ x : Vec, fderiv ℝ (moving δ a v) (t,x) (totalEnergy s (t,x),totalFlux s (t,x))) =
      ∫ x : Vec, fderiv ℝ (moving δ a v) (t,x) (1,0)*totalEnergy s (t,x) +
        fderiv ℝ (moving δ a v) (t,x) (0,totalFlux s (t,x)) := by
    apply integral_congr_ae
    filter_upwards with x
    have h : (totalEnergy s (t,x),totalFlux s (t,x)) =
        totalEnergy s (t,x) • ((1:ℝ), (0:Vec)) + (0,totalFlux s (t,x)) := by ext <;> simp
    rw [h,map_add,map_smul]
    simp only [smul_eq_mul]
    ring
  rw [eq]
  exact core

theorem moving_energy_order {d : Datum} {s : Solution} (hs : Classical d s)
    {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) (a : ℝ) :
    soft s δ a 1 0 ≤ soft s δ a 1 T ∧ soft s δ a (-1) T ≤ soft s δ a (-1) 0 := by
  have interior (t : ℝ) (ht : t ∈ interior (Icc 0 T)) : t ∈ Ioo 0 T := by rwa [interior_Icc] at ht
  constructor
  · have mono : MonotoneOn (soft s δ a 1) (Icc 0 T) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T) (soft_continuous hs hT hδ _ _)
      · intro t ht; exact (weighted_energy_derivative hs hδ a 1 (interior t ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(weighted_energy_derivative hs hδ a 1 (interior t ht)).deriv]
        apply integral_nonneg
        intro x
        exact (moving_signs hδ _ _ _ (classical_total_flux_bound hs (interior t ht).1.le x)).1
    exact mono ⟨le_rfl,hT⟩ ⟨hT,le_rfl⟩ hT
  · have anti : AntitoneOn (soft s δ a (-1)) (Icc 0 T) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) (soft_continuous hs hT hδ _ _)
      · intro t ht; exact (weighted_energy_derivative hs hδ a (-1) (interior t ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(weighted_energy_derivative hs hδ a (-1) (interior t ht)).deriv]
        apply integral_nonpos
        intro x
        exact (moving_signs hδ _ _ _ (classical_total_flux_bound hs (interior t ht).1.le x)).2
    exact anti ⟨le_rfl,hT⟩ ⟨hT,le_rfl⟩ hT

theorem causal_box_sandwich {d : Datum} {s : Solution} (hs : Classical d s)
    {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) (a : ℝ) :
    observed s 0 (a-T-δ) ≤ observed s T a ∧ observed s T a ≤ observed s 0 (a+T+δ) := by
  constructor
  · have h := ((fixed_sandwich hs (t:=0) le_rfl hδ (a-T) 1).1.trans
      (moving_energy_order hs hT hδ (a-T)).1).trans (fixed_sandwich hs hT hδ (a-T) 1).2
    convert h using 2 <;> ring
  · have h := ((fixed_sandwich hs hT hδ (a+T+δ) (-1)).1.trans
      (moving_energy_order hs hT hδ (a+T+δ)).2).trans (fixed_sandwich hs (t:=0) le_rfl hδ (a+T+δ) (-1)).2
    convert h using 2 <;> ring

theorem initial_shell_bracket {d : Datum} {s : Solution} (hs : Classical d s)
    {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) (a : ℝ) :
    -(∫ x in cube a \ cube (a-T-δ), totalEnergy s (0,x)) ≤ observed s T a-observed s 0 a ∧
    observed s T a-observed s 0 a ≤ ∫ x in cube (a+T+δ) \ cube a, totalEnergy s (0,x) := by
  have inner : cube (a-T-δ) ⊆ cube a := fun x hx i => (hx i).trans (by linarith)
  have outer : cube a ⊆ cube (a+T+δ) := fun x hx i => (hx i).trans (by linarith)
  have ie := classical_total_energy_integrable hs (t:=0) le_rfl
  rw [setIntegral_sdiff (cube_closed _).measurableSet ie.integrableOn inner,
      setIntegral_sdiff (cube_closed _).measurableSet ie.integrableOn outer]
  obtain ⟨hl,hr⟩ := causal_box_sandwich hs hT hδ a
  unfold observed at *
  constructor <;> linarith

theorem classical_spatial_support {d : Datum} {s : Solution} (hs : Classical d s)
    {T R : ℝ} (hT : 0 < T) (hE : ContDiffOn ℝ 2 s.E (Icc 0 T ×ˢ (univ : Set Vec)))
    (hB : ContDiffOn ℝ 2 s.B (Icc 0 T ×ˢ (univ : Set Vec)))
    (hinit : ∀ z : Phase, s.f (0,z) ≠ 0 → ‖z.1‖ ≤ R) {t : ℝ} (ht : t ∈ Icc 0 T)
    (z : Phase) (hz : s.f (t,z) ≠ 0) : ‖z.1‖ ≤ R+t := by
  obtain ⟨F⟩ := exists_phaseFlowOn hT hE hB
  obtain ⟨label,hit⟩ := (F.bijective t ht).2 z
  change F.flow label t=z at hit
  have pref := hs.energyPrefix hT.le
  have moved := F.transport pref.f_smooth pref.vlasov ht label
  rw [hit] at moved
  have origin := hinit label (fun h => hz (moved.trans h))
  have travel := (F.position_lipschitz label).dist_le_mul t ht 0 ⟨le_rfl,hT.le⟩
  simp only [hit,F.initial,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at travel
  have triangle := dist_triangle z.1 label.1 (0:Vec)
  rw [dist_zero_right,dist_zero_right] at triangle
  linarith

def field (s : Solution) (t : ℝ) (x : Vec) : ℝ := (‖s.E (t,x)‖^2+‖s.B (t,x)‖^2)/2

private theorem particle_zero {s : Solution} {t a : ℝ} (bound : ∀ z : Phase, s.f (t,z) ≠ 0 → ‖z.1‖ ≤ a)
    (x : Vec) (hx : x ∉ cube a) : particleEnergy s (t,x)=0 := by
  have hz (v : Vec) : s.f (t,x,v) = 0 := by
    by_contra h
    exact hx (fun i => (component_norm x i).trans (bound (x,v) h))
  simp [particleEnergy,hz]

theorem recorded_box_and_all_particles {d : Datum} {s : Solution} (hs : Classical d s)
    {a t : ℝ} (ht : 0 ≤ t) (bound : ∀ z : Phase, s.f (t,z) ≠ 0 → ‖z.1‖ ≤ a) :
    observed s t a = (∫ x in cube a, field s t x) + ∫ x : Vec, particleEnergy s (t,x) := by
  have ie : Integrable (field s t) :=
    ((hs.2.2.2.2.1.integrable_norm_sq ht).add (hs.2.2.2.2.2.1.integrable_norm_sq ht)).div_const 2
  have ip := classical_particle_energy_integrable hs ht
  change (∫ x in cube a, field s t x + particleEnergy s (t,x)) = _
  rw [integral_add ie.integrableOn ip.integrableOn,setIntegral_eq_integral_of_forall_compl_eq_zero (particle_zero bound)]

theorem shell_field_only {s : Solution} {a b : ℝ}
    (initial : ∀ z : Phase, s.f (0,z) ≠ 0 → ‖z.1‖ ≤ b) :
    (∫ x in cube a \ cube b, totalEnergy s (0,x)) = ∫ x in cube a \ cube b, field s 0 x := by
  apply setIntegral_congr_fun ((cube_closed _).measurableSet.diff (cube_closed _).measurableSet)
  intro x hx
  change field s 0 x+particleEnergy s (0,x) = field s 0 x
  rw [particle_zero initial x hx.2,add_zero]

theorem drift_interval {actual initial estimate inward outward : ℝ}
    (h : -inward ≤ actual-initial ∧ actual-initial ≤ outward) :
    estimate-outward ≤ estimate-(actual-initial) ∧ estimate-(actual-initial) ≤ estimate+inward := by
  constructor <;> linarith [h.1,h.2]

theorem segment_drift_interval {u x y lo hi physical inward outward : ℝ} (hu : u ∈ Icc 0 1)
    (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) (hp : physical ∈ Icc (-inward) outward) :
    (1-u)*x+u*y-physical ∈ Icc (lo-outward) (hi+inward) := by
  have low := add_le_add (mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr hu.2))
    (mul_le_mul_of_nonneg_left hy.1 hu.1)
  have high := add_le_add (mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr hu.2))
    (mul_le_mul_of_nonneg_left hy.2 hu.1)
  constructor <;> linarith [hp.1,hp.2]

theorem field_error_from_drift (U U₀ K K₀ u u₀ k k₀ : ℝ) :
    |u-U| ≤ |(u+k-(u₀+k₀))-(U+K-(U₀+K₀))| + |u₀-U₀| + |(k-k₀)-(K-K₀)| := by
  have h := abs_add_le ((u+k-(u₀+k₀))-(U+K-(U₀+K₀))) (u₀-U₀)
  have j := abs_sub ((u+k-(u₀+k₀))-(U+K-(U₀+K₀))+(u₀-U₀)) ((k-k₀)-(K-K₀))
  convert j.trans (add_le_add_left h _) using 1
  congr 1
  ring

end CertifiedCausalBox
