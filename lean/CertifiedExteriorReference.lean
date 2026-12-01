import CertifiedExteriorRigidity

noncomputable section
open OAI.RVM MeasureTheory Set Filter Metric CertifiedCausalBox CertifiedCausalMonitor CertifiedExteriorRigidity
open scoped ContDiff Topology RealInnerProductSpace
namespace CertifiedExteriorReference

structure Electromagnetic where
  E : Field
  B : Field
  J : Field

structure Regular (s : Electromagnetic) : Prop where
  electric : ContDiffOn ℝ 1 s.E fieldHalfSpace
  magnetic : ContDiffOn ℝ 1 s.B fieldHalfSpace
  current : ∀ T : ℝ, 0 ≤ T → ContinuousOn s.J (Icc 0 T ×ˢ (univ : Set Vec))
  ampere : ∀ t : ℝ, 0 < t → ∀ x : Vec, deriv (fun u => s.E (u,x)) t-
    curl (fun y => s.B (t,y)) x = -s.J (t,x)
  faraday : ∀ t : ℝ, 0 < t → ∀ x : Vec, deriv (fun u => s.B (u,x)) t+
    curl (fun y => s.E (t,y)) x = 0

def liftFields (s : Solution) : Electromagnetic :=
  ⟨s.E,s.B,fun p => current (fun z => s.f (p.1,z)) p.2⟩

theorem lift_regular {d : Datum} {s : Solution} (hs : Classical d s) : Regular (liftFields s) := by
  refine ⟨hs.2.1,hs.2.2.1,fun T hT => hs.regularParticle.current_continuous_slab hT,?_,?_⟩
  · intro t ht x
    have h := (hs.2.2.2.2.2.2.2.1 t ht.le).2.1 x
    rwa [derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at h
  · intro t ht x
    have h := (hs.2.2.2.2.2.2.2.1 t ht.le).2.2.1 x
    rwa [derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at h

theorem difference_balance {s₁ s₂ : Electromagnetic}
    (h₁ : Regular s₁) (h₂ : Regular s₂) {t : ℝ} (ht : 0 < t) (x : Vec) :
    deriv (fun r => (‖s₁.E (r,x)-s₂.E (r,x)‖^2+‖s₁.B (r,x)-s₂.B (r,x)‖^2)/2) t +
      divergence (fun y => cross (s₁.E (t,y)-s₂.E (t,y)) (s₁.B (t,y)-s₂.B (t,y))) x =
        -dot (s₁.E (t,x)-s₂.E (t,x))
          (s₁.J (t,x)-s₂.J (t,x)) := by
  have hE₁ := field_differentiableAt_positive h₁.electric ht x
  have hB₁ := field_differentiableAt_positive h₁.magnetic ht x
  have hE₂ := field_differentiableAt_positive h₂.electric ht x
  have hB₂ := field_differentiableAt_positive h₂.magnetic ht x
  have hE₁t : DifferentiableAt ℝ (fun r : ℝ => s₁.E (r,x)) t := hE₁.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hB₁t : DifferentiableAt ℝ (fun r : ℝ => s₁.B (r,x)) t := hB₁.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hE₂t : DifferentiableAt ℝ (fun r : ℝ => s₂.E (r,x)) t := hE₂.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hB₂t : DifferentiableAt ℝ (fun r : ℝ => s₂.B (r,x)) t := hB₂.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hE₁x : DifferentiableAt ℝ (fun y : Vec => s₁.E (t,y)) x := hE₁.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hB₁x : DifferentiableAt ℝ (fun y : Vec => s₁.B (t,y)) x := hB₁.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hE₂x : DifferentiableAt ℝ (fun y : Vec => s₂.E (t,y)) x := hE₂.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hB₂x : DifferentiableAt ℝ (fun y : Vec => s₂.B (t,y)) x := hB₂.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have he₁ := h₁.ampere t ht x
  have hb₁ := h₁.faraday t ht x
  have he₂ := h₂.ampere t ht x
  have hb₂ := h₂.faraday t ht x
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


theorem reference_fields_agree {s₁ s₂ : Electromagnetic}
    (h₁ : Regular s₁) (h₂ : Regular s₂) {T R : ℝ} (hT : 0 ≤ T)
    (hE : ∀ x, s₁.E (0,x)=s₂.E (0,x)) (hB : ∀ x, s₁.B (0,x)=s₂.B (0,x))
    (equalJ : ∀ t ∈ Icc 0 T, ∀ x : Vec, R+t < ‖x‖ → s₁.J (t,x)=s₂.J (t,x))
    {x₀ : Vec} (hx : R+T < ‖x₀‖) :
    s₁.E (T,x₀)=s₂.E (T,x₀) ∧ s₁.B (T,x₀)=s₂.B (T,x₀) := by
  let de : Field := s₁.E-s₂.E
  let db : Field := s₁.B-s₂.B
  let dj := fun p : ℝ × Vec =>
    s₁.J p-s₂.J p
  let work := fun p : ℝ × Vec => -dot (de p) (dj p)
  let δ := (‖x₀‖-R-T)/2
  have hd : 0 < δ := by dsimp [δ]; linarith
  have gap : R+T+δ < ‖x₀‖ := by dsimp [δ]; linarith
  have subpos : Ioi (0:ℝ) ×ˢ (univ : Set Vec) ⊆ fieldHalfSpace := fun p hp => show 0 ≤ p.1 from hp.1.le
  have subslab : Icc (0:ℝ) T ×ˢ (univ : Set Vec) ⊆ fieldHalfSpace := fun p hp => hp.1.1
  have re : ContDiffOn ℝ 1 de fieldHalfSpace := h₁.electric.sub h₂.electric
  have rb : ContDiffOn ℝ 1 db fieldHalfSpace := h₁.magnetic.sub h₂.magnetic
  have reg : ContDiffOn ℝ 1 (maxwellEnergy de db) fieldHalfSpace :=
    ((re.norm_sq ℝ).add (rb.norm_sq ℝ)).div_const 2
  have fl : ContDiffOn ℝ 1 (maxwellFlux de db) (Ioi 0 ×ˢ (univ : Set Vec)) :=
    (contDiff_cross (k:=1)).contDiffOn.comp ((re.mono subpos).prodMk (rb.mono subpos))
      (fun _ _ => mem_univ _)
  have wc : ContinuousOn work (Icc 0 T ×ˢ (univ : Set Vec)) := by
    have cj : ContinuousOn dj (Icc 0 T ×ˢ (univ : Set Vec)) :=
      (h₁.current T hT).sub (h₂.current T hT)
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
        have jj := equalJ t ⟨ht.1.le,ht.2.le⟩ x away
        simp [work,dj,jj,dot]
      · have hpos : 0 ≤ T+δ-t := by linarith [ht.2]
        have hsquare := (sq_lt_sq₀ hpos (norm_nonneg (x-x₀))).mpr (lt_of_not_ge hdist)
        have gzero : coneCutoff (T+δ) (δ^2) x₀ (t,x)=0 := by
          apply Real.smoothTransition.zero_of_nonpos
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsquare.le) (sq_nonneg δ)
        rw [gzero,zero_mul])
    (fun t ht x => difference_balance h₁ h₂ ht.1 x)
    (by intro x; simp [maxwellEnergy,de,db,hE x,hB x])
  change (‖s₁.E (T,x₀)-s₂.E (T,x₀)‖^2+‖s₁.B (T,x₀)-s₂.B (T,x₀)‖^2)/2=0 at vanished
  constructor
  · apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖s₁.B (T,x₀)-s₂.B (T,x₀)‖,norm_nonneg (s₁.E (T,x₀)-s₂.E (T,x₀))]
  · apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖s₁.E (T,x₀)-s₂.E (T,x₀)‖,norm_nonneg (s₁.B (T,x₀)-s₂.B (T,x₀))]


def exterior (s : Electromagnetic) (t a : ℝ) := ∫ x in (cube a)ᶜ, maxwellEnergy s.E s.B (t,x)

theorem exterior_readout {d : Datum} {s : Solution} (hs : Classical d s)
    {u : Electromagnetic} (hu : Regular u) {T R a : ℝ} (hT : 0 < T)
    (smoothE : ContDiffOn ℝ 2 s.E (Icc 0 T ×ˢ (univ : Set Vec)))
    (smoothB : ContDiffOn ℝ 2 s.B (Icc 0 T ×ˢ (univ : Set Vec)))
    (hE : ∀ x, s.E (0,x)=u.E (0,x)) (hB : ∀ x, s.B (0,x)=u.B (0,x))
    (h₀ : ∀ z : Phase, s.f (0,z) ≠ 0 → ‖z.1‖ ≤ R)
    (refJ : ∀ t ∈ Icc 0 T, ∀ x : Vec, R+t < ‖x‖ → u.J (t,x)=0)
    (gap : R+T ≤ a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    observedKinetic s t a=observedKinetic s 0 a+exterior u 0 a-exterior u t a := by
  have support := fun v (hv : v ∈ Icc 0 T) => classical_spatial_support hs hT smoothE smoothB h₀ hv
  have hr (v : ℝ) (hv : v ∈ Icc 0 T) : R+v ≤ a := by linarith [hv.2]
  have ht₀ : R ≤ a := by linarith
  have extEq (v : ℝ) (hv : v ∈ Icc 0 T) :
      (∫ x in (cube a)ᶜ, totalEnergy s (v,x))=exterior u v a := by
    apply setIntegral_congr_fun (cube_closed a).measurableSet.compl
    intro x hx
    have away : R+v < ‖x‖ := by
      apply lt_of_le_of_lt (hr v hv)
      by_contra! hn
      exact hx (fun i => (show |x i| ≤ ‖x‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i).trans hn)
    have eq := reference_fields_agree (lift_regular hs) hu hv.1 hE hB
      (fun t ht x hx => (current_outside (support t ⟨ht.1,ht.2.trans hv.2⟩) hx).trans
        (refJ t ⟨ht.1,ht.2.trans hv.2⟩ x hx).symm) away
    have noParticles (w : Vec) : s.f (v,x,w)=0 := by
      by_contra h
      exact (not_le.mpr away) (support v hv (x,w) h)
    change (‖s.E (v,x)‖^2+‖s.B (v,x)‖^2)/2+particleEnergy s (v,x)=_
    change s.E (v,x)=u.E (v,x) ∧ s.B (v,x)=u.B (v,x) at eq
    simp [maxwellEnergy,eq.1,eq.2,particleEnergy,noParticles]
  have split (v : ℝ) (hv : v ∈ Icc 0 T) :
      observed s v a+exterior u v a=∫ x : Vec, totalEnergy s (0,x) := by
    rw [← extEq v hv]
    exact (integral_add_compl (cube_closed a).measurableSet (classical_total_energy_integrable hs hv.1)).trans
      ((hs.energyPrefix hv.1).energy_conservation hv.1)
  have dr := same_drift hs hT smoothE smoothB ht (fun z hz => (h₀ z hz).trans ht₀)
    (fun z hz => (support t ht z hz).trans (hr t ht))
  linarith [split t ht,split 0 ⟨le_rfl,hT.le⟩]

end CertifiedExteriorReference
