import CertifiedCausalMonitor
import OAI.Analysis.VlasovMaxwell.Maxwell.DifferenceFieldEnergy
import OAI.Analysis.VlasovMaxwell.Retarded.ElectricConeBoundary

/- The first three proofs adapt local energy calculus from the frozen OAI RVM
   corpus and its archived forced-energy extension. The source restriction and
   conclusion for different particle distributions are additional. -/
noncomputable section
open OAI.RVM MeasureTheory Set Filter Metric CertifiedCausalBox CertifiedCausalMonitor
open scoped ContDiff Topology RealInnerProductSpace
namespace CertifiedExteriorRigidity
theorem deriv_moving_forced_energy {e r : ℝ × Vec → ℝ} {t : ℝ} {S : ℝ × Vec → Vec}
    {U : Set ℝ} (hU : IsOpen U)
    (he : ContDiffOn ℝ 1 e (U ×ˢ (univ : Set Vec)))
    (hSg : ContDiffOn ℝ 1 S (U ×ˢ (univ : Set Vec)))
    (hr : Continuous (fun x : Vec => r (t,x)))
    (hbalance : ∀ x, deriv (fun s => e (s,x)) t + divergence (fun y => S (t,y)) x = r (t,x))
    {g : ℝ × Vec → ℝ} {K : Set Vec} (hK : IsCompact K)
    (hg : ContDiffOn ℝ 1 g (U ×ˢ (univ : Set Vec)))
    (hz : ∀ r ∈ U, ∀ x ∉ K, g (r,x)=0)
    (ht : t ∈ U) :
    HasDerivAt (fun r => ∫ x : Vec, g (r,x) * e (r,x))
      (∫ x : Vec, fderiv ℝ g (t,x) (1,0) * e (t,x) +
        fderiv ℝ g (t,x) (0,S (t,x)) + g (t,x)*r (t,x)) t := by
  have hE := he
  have hF : ContDiffOn ℝ 1 (fun p => g p * e p)
      (U ×ˢ (univ : Set Vec)) := hg.mul hE
  have hzF : ∀ r ∈ U, ∀ x ∉ K, g (r,x)*e (r,x)=0 := by
    intro r hr x hx
    rw [hz r hr x hx,zero_mul]
  have hd := hasFDerivAt_integral_uniform_support hU hK ht hF hzF
  have hi := fderiv_integral_uniform_support_apply hU hK ht hF hzF (1:ℝ)
  have hgg : ContDiff ℝ 1 (fun x => g (t,x)) := by
    apply ContDiffOn.comp_contDiff hg (contDiff_const.prodMk contDiff_id)
    intro x
    exact ⟨ht,mem_univ x⟩
  have hS : ContDiff ℝ 1 (fun x => S (t,x)) := by
    apply ContDiffOn.comp_contDiff hSg
      (contDiff_const.prodMk contDiff_id)
    intro x
    exact ⟨ht,mem_univ x⟩
  have hEc : Continuous (fun x => e (t,x)) := by
    apply hE.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    intro x
    exact ⟨ht,mem_univ x⟩
  have hgD : Continuous (fun x => fderiv ℝ g (t,x)) := by
    apply (hg.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)).comp_continuous
      (continuous_const.prodMk continuous_id)
    intro x
    exact ⟨ht,mem_univ x⟩
  have hDc : HasCompactSupport (fun x => fderiv ℝ g (t,x)) :=
    compactSupport_param_fderiv hU hK ht hz
  have hgC : HasCompactSupport (fun x => g (t,x)) :=
    compactSupport_of_zero_off hK (hz t ht)
  have hgDapply (v : ℝ × Vec) : HasCompactSupport (fun x => fderiv ℝ g (t,x) v) := by
    apply compactSupport_of_zero_off hDc
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx,zero_apply]
  have hIr : Integrable (fun x => g (t,x)*r (t,x)) :=
    (hgg.continuous.mul hr).integrable_of_hasCompactSupport hgC.mul_right
  have hIt : Integrable (fun x => fderiv ℝ g (t,x) (1,0) * e (t,x)) :=
    ((hgD.clm_apply continuous_const).mul hEc).integrable_of_hasCompactSupport
      (hgDapply (1,0)).mul_right
  have hIa : Integrable (fun x => g (t,x) * divergence (fun y => S (t,y)) x) :=
    (hgg.continuous.mul (continuous_divergence hS)).integrable_of_hasCompactSupport hgC.mul_right
  have hIs : Integrable (fun x => fderiv ℝ (fun y => g (t,y)) x (S (t,x))) :=
    ((hgg.continuous_fderiv (by simp)).clm_apply hS.continuous).integrable_of_hasCompactSupport
      (compactSupport_of_zero_off (hgC.fderiv ℝ) (by
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport hx,zero_apply]))
  have heq : ∀ x : Vec,
      fderiv ℝ (fun p => g p * e p) (t,x) (1,0) =
        fderiv ℝ g (t,x) (1,0) * e (t,x) -
          g (t,x) * divergence (fun y => S (t,y)) x + g (t,x)*r (t,x) := by
    intro x
    have hn : U ×ˢ (univ : Set Vec) ∈ 𝓝 (t,x) :=
      (hU.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩
    have hg' := (hg.contDiffAt hn).differentiableAt (by simp)
    have hE' := (hE.contDiffAt hn).differentiableAt (by simp)
    change fderiv ℝ (g * e) (t,x) (1,0) = _
    rw [fderiv_mul hg' hE',add_apply,
      smul_apply,smul_apply,
      smul_eq_mul,smul_eq_mul,← deriv_time_slice hE']
    have hl := hbalance x
    rw [show deriv (fun r => e (r,x)) t =
      r (t,x)-divergence (fun y => S (t,y)) x by linarith]
    ring
  have hxder (x v : Vec) : fderiv ℝ (fun y => g (t,y)) x v = fderiv ℝ g (t,x) (0,v) := by
    have hn : U ×ˢ (univ : Set Vec) ∈ 𝓝 (t,x) :=
      (hU.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩
    have hh := ((hg.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    change HasFDerivAt (fun y => g (t,y)) _ x at hh
    rw [hh.fderiv]
    simp
  have hh : deriv (fun r => ∫ x : Vec, g (r,x) * e (r,x)) t =
      ∫ x : Vec, fderiv ℝ g (t,x) (1,0) * e (t,x) +
        fderiv ℝ g (t,x) (0,S (t,x)) + g (t,x)*r (t,x) := by
    change fderiv ℝ (fun r => ∫ x : Vec, g (r,x) * e (r,x)) t 1 = _
    rw [hi]
    simp only [heq]
    rw [integral_add (hIt.sub' hIa) hIr,integral_sub hIt hIa,
      integral_mul_divergence hS hgg hgC,sub_neg_eq_add]
    simp_rw [← hxder]
    rw [← integral_add hIt hIs]
    exact (integral_add (hIt.add hIs) hIr).symm
  exact hh ▸ hd.differentiableAt.hasDerivAt


theorem localized_source_vanishes {e r : ℝ × Vec → ℝ} {S : ℝ × Vec → Vec} {T δ : ℝ} (x₀ : Vec) (hδ : 0 < δ)
    (hT : 0 ≤ T)
    (he : ContDiffOn ℝ 1 e (Ioi 0 ×ˢ (univ : Set Vec)))
    (hS : ContDiffOn ℝ 1 S (Ioi 0 ×ˢ (univ : Set Vec)))
    (hec : ContinuousOn e (Icc 0 T ×ˢ (univ : Set Vec)))
    (he0 : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ e (t,x))
    (hflux : ∀ t ∈ Ioo 0 T, ∀ x, ‖S (t,x)‖ ≤ e (t,x))
    (hr : ∀ t ∈ Ioo 0 T, Continuous (fun x : Vec => r (t,x)))
    (hwork : ∀ t ∈ Ioo 0 T, ∀ x, coneCutoff (T+δ) (δ^2) x₀ (t,x)*r (t,x)=0)
    (hcons : ∀ t ∈ Ioo 0 T, ∀ x,
      deriv (fun r => e (r,x)) t + divergence (fun y => S (t,y)) x = r (t,x))
    (hinit : ∀ x, e (0,x)=0) : e (T,x₀)=0 := by
  let R := T+δ
  let g := coneCutoff R (δ^2) x₀
  let G : ℝ → ℝ := fun t => ∫ x : Vec, g (t,x)*e (t,x)
  have hsub : Icc (0:ℝ) T ⊆ Icc 0 R := by intro t ht; exact ⟨ht.1,by dsimp [R]; linarith [ht.2]⟩
  have hgc : ContDiff ℝ 1 g := contDiff_coneCutoff R (δ^2) x₀
  have hgz : ∀ t ∈ Icc 0 T, ∀ x ∉ closedBall x₀ R, g (t,x)=0 := by
    intro t ht x hx
    exact coneCutoff_zero_outside (sq_pos_of_pos hδ) (hsub ht) hx
  have hGc : ContinuousOn G (Icc 0 T) := by
    apply continuousOn_integral_uniform_support (isCompact_closedBall x₀ R)
      (hgc.continuous.continuousOn.mul hec)
    intro t ht x hx
    change g (t,x)*e (t,x)=0
    rw [hgz t ht x hx,zero_mul]
  have hder (t : ℝ) (ht : t ∈ Ioo 0 T) :=
    deriv_moving_forced_energy isOpen_Ioo
      (he.mono (by intro p hp; exact ⟨hp.1.1,hp.2⟩))
      (hS.mono (by intro p hp; exact ⟨hp.1.1,hp.2⟩)) (hr t ht) (hcons t ht)
      (isCompact_closedBall x₀ R) hgc.contDiffOn
      (fun r hr x hx => hgz r ⟨hr.1.le,hr.2.le⟩ x hx) ht
  have hanti : AntitoneOn G (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hGc
    · intro t ht
      rw [interior_Icc] at ht
      exact (hder t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hder t ht).deriv]
      apply integral_nonpos
      intro x
      change _ + g (t,x)*r (t,x) ≤ 0
      rw [show g (t,x)*r (t,x)=0 from hwork t ht x,add_zero]
      exact cone_energy_integrand_nonpos (sq_pos_of_pos hδ) (hsub ⟨ht.1.le,ht.2.le⟩).2
        (he0 t ⟨ht.1.le,ht.2.le⟩ x) (hflux t ht x) x x₀
  have hG0 : G 0 = 0 := by simp [G,hinit]
  have hGn : ∀ x, 0 ≤ g (T,x)*e (T,x) := fun x =>
    mul_nonneg (Real.smoothTransition.nonneg _) (he0 T ⟨hT,le_rfl⟩ x)
  have hGT : G T = 0 := le_antisymm
    (by simpa only [hG0] using hanti ⟨le_rfl,hT⟩ ⟨hT,le_rfl⟩ hT)
    (integral_nonneg hGn)
  have hTc : Continuous (fun x => g (T,x)*e (T,x)) :=
    (hgc.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (hec.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨⟨hT,le_rfl⟩,mem_univ x⟩))
  have hI : Integrable (fun x => g (T,x)*e (T,x)) :=
    hTc.integrable_of_hasCompactSupport ((compactSupport_of_zero_off (isCompact_closedBall x₀ R)
      (hgz T ⟨hT,le_rfl⟩)).mul_right)
  have hae := (integral_eq_zero_iff_of_nonneg hGn hI).mp hGT
  have hpoint := congrFun (Measure.eq_of_ae_eq (μ:=volume) hae hTc continuous_const) x₀
  have hval : g (T,x₀)=1 := by simp [g,coneCutoff,coneArgument,R,ne_of_gt (sq_pos_of_pos hδ)]
  simpa only [hval,one_mul,Pi.zero_apply] using hpoint

theorem difference_maxwell_local_two_data {d₁ d₂ : Datum} {s₁ s₂ : Solution}
    (h₁ : Classical d₁ s₁) (h₂ : Classical d₂ s₂) {t : ℝ} (ht : 0 < t) (x : Vec) :
    deriv (fun r => (‖s₁.E (r,x)-s₂.E (r,x)‖^2+‖s₁.B (r,x)-s₂.B (r,x)‖^2)/2) t +
      divergence (fun y => cross (s₁.E (t,y)-s₂.E (t,y)) (s₁.B (t,y)-s₂.B (t,y))) x =
        -dot (s₁.E (t,x)-s₂.E (t,x))
          (current (fun z => s₁.f (t,z)) x-current (fun z => s₂.f (t,z)) x) := by
  have hE₁ := field_differentiableAt_positive h₁.2.1 ht x
  have hB₁ := field_differentiableAt_positive h₁.2.2.1 ht x
  have hE₂ := field_differentiableAt_positive h₂.2.1 ht x
  have hB₂ := field_differentiableAt_positive h₂.2.2.1 ht x
  have hE₁t : DifferentiableAt ℝ (fun r : ℝ => s₁.E (r,x)) t := hE₁.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hB₁t : DifferentiableAt ℝ (fun r : ℝ => s₁.B (r,x)) t := hB₁.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hE₂t : DifferentiableAt ℝ (fun r : ℝ => s₂.E (r,x)) t := hE₂.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hB₂t : DifferentiableAt ℝ (fun r : ℝ => s₂.B (r,x)) t := hB₂.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hE₁x : DifferentiableAt ℝ (fun y : Vec => s₁.E (t,y)) x := hE₁.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hB₁x : DifferentiableAt ℝ (fun y : Vec => s₁.B (t,y)) x := hB₁.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hE₂x : DifferentiableAt ℝ (fun y : Vec => s₂.E (t,y)) x := hE₂.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hB₂x : DifferentiableAt ℝ (fun y : Vec => s₂.B (t,y)) x := hB₂.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have he₁ := (h₁.2.2.2.2.2.2.2.1 t ht.le).2.1 x
  have hb₁ := (h₁.2.2.2.2.2.2.2.1 t ht.le).2.2.1 x
  have he₂ := (h₂.2.2.2.2.2.2.2.1 t ht.le).2.1 x
  have hb₂ := (h₂.2.2.2.2.2.2.2.1 t ht.le).2.2.1 x
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at he₁ hb₁ he₂ hb₂
  apply maxwell_energy_balance (E := s₁.E-s₂.E) (B := s₁.B-s₂.B) (hE₁.sub hE₂) (hB₁.sub hB₂)
  · change deriv ((fun r => s₁.E (r,x))-(fun r => s₂.E (r,x))) t -
      curl ((fun y => s₁.B (t,y))-(fun y => s₂.B (t,y))) x = _
    rw [deriv_sub hE₁t hE₂t,curl_sub hB₁x hB₂x]
    calc
      _ = (deriv (fun r => s₁.E (r,x)) t-curl (fun y => s₁.B (t,y)) x)-
        (deriv (fun r => s₂.E (r,x)) t-curl (fun y => s₂.B (t,y)) x) := by abel
      _ = _ := by rw [he₁,he₂]; abel
  · change deriv ((fun r => s₁.B (r,x))-(fun r => s₂.B (r,x))) t +
      curl ((fun y => s₁.E (t,y))-(fun y => s₂.E (t,y))) x = _
    rw [deriv_sub hB₁t hB₂t,curl_sub hE₁x hE₂x]
    calc
      _ = (deriv (fun r => s₁.B (r,x)) t+curl (fun y => s₁.E (t,y)) x)-
        (deriv (fun r => s₂.B (r,x)) t+curl (fun y => s₂.E (t,y)) x) := by abel
      _ = _ := by rw [hb₁,hb₂]; simp


theorem current_outside {s : Solution} {R t : ℝ}
    (hs : ∀ z : Phase, s.f (t,z) ≠ 0 → ‖z.1‖ ≤ R) {x : Vec} (hx : R < ‖x‖) :
    current (fun z => s.f (t,z)) x=0 := by
  have hz (v : Vec) : s.f (t,x,v)=0 := by
    by_contra h
    exact (not_le.mpr hx) (hs (x,v) h)
  simp [current,hz]

theorem fields_agree_outside {d₁ d₂ : Datum} {s₁ s₂ : Solution}
    (h₁ : Classical d₁ s₁) (h₂ : Classical d₂ s₂) {T R : ℝ} (hT : 0 ≤ T)
    (hE : ∀ x, s₁.E (0,x)=s₂.E (0,x)) (hB : ∀ x, s₁.B (0,x)=s₂.B (0,x))
    (supp₁ : ∀ t ∈ Icc 0 T, ∀ z : Phase, s₁.f (t,z) ≠ 0 → ‖z.1‖ ≤ R+t)
    (supp₂ : ∀ t ∈ Icc 0 T, ∀ z : Phase, s₂.f (t,z) ≠ 0 → ‖z.1‖ ≤ R+t)
    {x₀ : Vec} (hx : R+T < ‖x₀‖) :
    s₁.E (T,x₀)=s₂.E (T,x₀) ∧ s₁.B (T,x₀)=s₂.B (T,x₀) := by
  let de : Field := s₁.E-s₂.E
  let db : Field := s₁.B-s₂.B
  let dj := fun p : ℝ × Vec =>
    current (fun z => s₁.f (p.1,z)) p.2-current (fun z => s₂.f (p.1,z)) p.2
  let work := fun p : ℝ × Vec => -dot (de p) (dj p)
  let δ := (‖x₀‖-R-T)/2
  have hd : 0 < δ := by dsimp [δ]; linarith
  have gap : R+T+δ < ‖x₀‖ := by dsimp [δ]; linarith
  have subpos : Ioi (0:ℝ) ×ˢ (univ : Set Vec) ⊆ fieldHalfSpace := fun p hp => show 0 ≤ p.1 from hp.1.le
  have subslab : Icc (0:ℝ) T ×ˢ (univ : Set Vec) ⊆ fieldHalfSpace := fun p hp => hp.1.1
  have re : ContDiffOn ℝ 1 de fieldHalfSpace := h₁.2.1.sub h₂.2.1
  have rb : ContDiffOn ℝ 1 db fieldHalfSpace := h₁.2.2.1.sub h₂.2.2.1
  have reg : ContDiffOn ℝ 1 (maxwellEnergy de db) fieldHalfSpace :=
    ((re.norm_sq ℝ).add (rb.norm_sq ℝ)).div_const 2
  have fl : ContDiffOn ℝ 1 (maxwellFlux de db) (Ioi 0 ×ˢ (univ : Set Vec)) :=
    (contDiff_cross (k:=1)).contDiffOn.comp ((re.mono subpos).prodMk (rb.mono subpos))
      (fun _ _ => mem_univ _)
  have wc : ContinuousOn work (Icc 0 T ×ˢ (univ : Set Vec)) := by
    have cj : ContinuousOn dj (Icc 0 T ×ˢ (univ : Set Vec)) :=
      (h₁.regularParticle.current_continuous_slab hT).sub (h₂.regularParticle.current_continuous_slab hT)
    change ContinuousOn (fun p => -dot (de p) (dj p)) _
    simp_rw [dot_eq_inner]
    apply ContinuousOn.neg
    exact continuous_inner.comp_continuousOn ((re.continuousOn.mono subslab).prodMk cj)
  have vanished := localized_source_vanishes (e:=maxwellEnergy de db) (S:=maxwellFlux de db)
    (r:=work) x₀ hd hT (reg.mono subpos) fl (reg.continuousOn.mono subslab)
    (fun t _ x => maxwellEnergy_nonneg de db (t,x))
    (fun t _ x => maxwellFlux_le de db (t,x))
    (fun t ht => wc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨⟨ht.1.le,ht.2.le⟩,mem_univ x⟩))
    (by
      intro t ht x
      by_cases hdist : ‖x-x₀‖ ≤ T+δ-t
      · have tri : ‖x₀‖ ≤ ‖x-x₀‖+‖x‖ := by
          simpa only [dist_eq_norm,sub_zero,norm_sub_rev x₀ x] using dist_triangle x₀ x (0:Vec)
        have away : R+t < ‖x‖ := by linarith
        have j₁ := current_outside (supp₁ t ⟨ht.1.le,ht.2.le⟩) away
        have j₂ := current_outside (supp₂ t ⟨ht.1.le,ht.2.le⟩) away
        simp [work,dj,j₁,j₂,dot]
      · have hpos : 0 ≤ T+δ-t := by linarith [ht.2]
        have hsquare := (sq_lt_sq₀ hpos (norm_nonneg (x-x₀))).mpr (lt_of_not_ge hdist)
        have gzero : coneCutoff (T+δ) (δ^2) x₀ (t,x)=0 := by
          apply Real.smoothTransition.zero_of_nonpos
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsquare.le) (sq_nonneg δ)
        rw [gzero,zero_mul])
    (fun t ht x => difference_maxwell_local_two_data h₁ h₂ ht.1 x)
    (by intro x; simp [maxwellEnergy,de,db,hE x,hB x])
  change (‖s₁.E (T,x₀)-s₂.E (T,x₀)‖^2+‖s₁.B (T,x₀)-s₂.B (T,x₀)‖^2)/2=0 at vanished
  constructor
  · apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖s₁.B (T,x₀)-s₂.B (T,x₀)‖,norm_nonneg (s₁.E (T,x₀)-s₂.E (T,x₀))]
  · apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖s₁.E (T,x₀)-s₂.E (T,x₀)‖,norm_nonneg (s₁.B (T,x₀)-s₂.B (T,x₀))]

theorem combined_contrast {d₁ d₂ : Datum} {s₁ s₂ : Solution}
    (h₁ : Classical d₁ s₁) (h₂ : Classical d₂ s₂) {T R a : ℝ} (hT : 0 < T)
    (smoothE₁ : ContDiffOn ℝ 2 s₁.E (Icc 0 T ×ˢ (univ : Set Vec)))
    (smoothB₁ : ContDiffOn ℝ 2 s₁.B (Icc 0 T ×ˢ (univ : Set Vec)))
    (smoothE₂ : ContDiffOn ℝ 2 s₂.E (Icc 0 T ×ˢ (univ : Set Vec)))
    (smoothB₂ : ContDiffOn ℝ 2 s₂.B (Icc 0 T ×ˢ (univ : Set Vec)))
    (hE : ∀ x, s₁.E (0,x)=s₂.E (0,x)) (hB : ∀ x, s₁.B (0,x)=s₂.B (0,x))
    (h₁₀ : ∀ z : Phase, s₁.f (0,z) ≠ 0 → ‖z.1‖ ≤ R)
    (h₂₀ : ∀ z : Phase, s₂.f (0,z) ≠ 0 → ‖z.1‖ ≤ R)
    (gap : R+T ≤ a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    observedKinetic s₂ t a-observedKinetic s₁ t a=kinetic s₂ 0-kinetic s₁ 0 := by
  have support₁ := fun u (hu : u ∈ Icc 0 T) => classical_spatial_support h₁ hT smoothE₁ smoothB₁ h₁₀ hu
  have support₂ := fun u (hu : u ∈ Icc 0 T) => classical_spatial_support h₂ hT smoothE₂ smoothB₂ h₂₀ hu
  have hR : R ≤ a := by linarith
  have hr (u : ℝ) (hu : u ∈ Icc 0 T) : R+u ≤ a := by linarith [hu.2]
  have zeroOutside (s : Solution) (u : ℝ) (x : Vec) (away : R+u < ‖x‖)
      (supp : ∀ z : Phase, s.f (u,z) ≠ 0 → ‖z.1‖ ≤ R+u) : particleEnergy s (u,x)=0 := by
    have hz (v : Vec) : s.f (u,x,v)=0 := by
      by_contra h
      exact (not_le.mpr away) (supp (x,v) h)
    simp [particleEnergy,hz]
  have extEnergy (u : ℝ) (hu : u ∈ Icc 0 T) :
      (∫ x in (cube a)ᶜ, totalEnergy s₁ (u,x))=∫ x in (cube a)ᶜ, totalEnergy s₂ (u,x) := by
    apply setIntegral_congr_fun (cube_closed a).measurableSet.compl
    intro x hx
    have nx : a < ‖x‖ := by
      by_contra! hn
      exact hx (fun i => (show |x i| ≤ ‖x‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i).trans hn)
    have away := lt_of_le_of_lt (hr u hu) nx
    have eq := fields_agree_outside h₁ h₂ hu.1 hE hB
      (fun v hv => support₁ v ⟨hv.1,hv.2.trans hu.2⟩)
      (fun v hv => support₂ v ⟨hv.1,hv.2.trans hu.2⟩) away
    simp only [totalEnergy,eq.1,eq.2,zeroOutside s₁ u x away (support₁ u hu),
      zeroOutside s₂ u x away (support₂ u hu)]
  have split {d : Datum} {s : Solution} (hs : Classical d s) (u : ℝ) (hu : 0 ≤ u) :
      observed s u a+(∫ x in (cube a)ᶜ, totalEnergy s (u,x))=∫ x : Vec, totalEnergy s (0,x) :=
    (integral_add_compl (cube_closed a).measurableSet (classical_total_energy_integrable hs hu)).trans
      ((hs.energyPrefix hu).energy_conservation hu)
  have field₀ : (∫ x in cube a, field s₁ 0 x)=∫ x in cube a, field s₂ 0 x := by
    apply setIntegral_congr_fun (cube_closed a).measurableSet
    intro x _
    simp only [field,hE x,hB x]
  have d₁' := same_drift h₁ hT smoothE₁ smoothB₁ ht (fun z hz => (h₁₀ z hz).trans hR)
    (fun z hz => (support₁ t ht z hz).trans (hr t ht))
  have d₂' := same_drift h₂ hT smoothE₂ smoothB₂ ht (fun z hz => (h₂₀ z hz).trans hR)
    (fun z hz => (support₂ t ht z hz).trans (hr t ht))
  have zt := extEnergy t ht
  have zz := extEnergy 0 ⟨le_rfl,hT.le⟩
  have ht₁ := split h₁ t ht.1
  have ht₂ := split h₂ t ht.1
  have h0₁ := split h₁ 0 le_rfl
  have h0₂ := split h₂ 0 le_rfl
  unfold observedKinetic at d₁' d₂' ⊢
  linarith

end CertifiedExteriorRigidity
