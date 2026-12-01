import CertifiedFiniteWindow

/- Local version of the finite-window calculation. The cut-off balance and Maxwell
   difference calculation follow CertifiedFiniteWindow.cone_local and exterior_agreement.
   Only the backward ball of initial data and currents on its shrinking cone enter here. -/
noncomputable section
open OAI.RVM MeasureTheory Set Filter Metric CertifiedCausalBox CertifiedCausalMonitor
open CertifiedExteriorRigidity CertifiedExteriorReference CertifiedBoxFlux CertifiedPulseReference CertifiedFiniteWindow
open scoped ContDiff Topology RealInnerProductSpace BigOperators

namespace PlasmaBench.Window

theorem localized_cone_energy {e r : ℝ × Vec → ℝ} {S : ℝ × Vec → Vec} {T δ : ℝ} (x₀ : Vec) (hδ : 0 < δ)
    (hT : 0 ≤ T)
    (he : ContDiffOn ℝ 1 e (Ioo 0 T ×ˢ (univ : Set Vec)))
    (hS : ContDiffOn ℝ 1 S (Ioo 0 T ×ˢ (univ : Set Vec)))
    (hec : ContinuousOn e (Icc 0 T ×ˢ (univ : Set Vec)))
    (he0 : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ e (t,x))
    (hflux : ∀ t ∈ Ioo 0 T, ∀ x, ‖S (t,x)‖ ≤ e (t,x))
    (hr : ∀ t ∈ Ioo 0 T, Continuous (fun x : Vec => r (t,x)))
    (hwork : ∀ t ∈ Ioo 0 T, ∀ x, coneCutoff (T+δ) (δ^2) x₀ (t,x)*r (t,x)=0)
    (hcons : ∀ t ∈ Ioo 0 T, ∀ x,
      deriv (fun r => e (r,x)) t + divergence (fun y => S (t,y)) x = r (t,x))
    (hinit : ∀ x ∈ closedBall x₀ (T+δ), e (0,x)=0) : e (T,x₀)=0 := by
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
      he
      hS (hr t ht) (hcons t ht)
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
  have hG0 : G 0 = 0 := by
    have zero : ∀ x : Vec, g (0,x)*e (0,x)=0 := by
      intro x
      by_cases hx : x ∈ closedBall x₀ R
      · rw [hinit x hx, mul_zero]
      · rw [hgz 0 ⟨le_rfl,hT⟩ x hx, zero_mul]
    simp [G,zero]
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

theorem cone_agreement {s₁ s₂ : Electromagnetic} {T δ : ℝ} {x₀ : Vec}
    (h₁ : RegularOn s₁ T) (h₂ : RegularOn s₂ T) (hT : 0 ≤ T) (hd : 0 < δ)
    (hE : ∀ x ∈ closedBall x₀ (T+δ), s₁.E (0,x)=s₂.E (0,x))
    (hB : ∀ x ∈ closedBall x₀ (T+δ), s₁.B (0,x)=s₂.B (0,x))
    (equalJ : ∀ t ∈ Icc 0 T, ∀ x : Vec, ‖x-x₀‖ ≤ T+δ-t → s₁.J (t,x)=s₂.J (t,x)) :
    s₁.E (T,x₀)=s₂.E (T,x₀) ∧ s₁.B (T,x₀)=s₂.B (T,x₀) := by
  let de : Field := s₁.E-s₂.E
  let db : Field := s₁.B-s₂.B
  let dj := fun p : ℝ × Vec =>
    s₁.J p-s₂.J p
  let work := fun p : ℝ × Vec => -dot (de p) (dj p)
  have subpos : Ioo (0:ℝ) T ×ˢ (univ : Set Vec) ⊆ slab T :=
    Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have re : ContDiffOn ℝ 1 de (slab T) := h₁.electric.sub h₂.electric
  have rb : ContDiffOn ℝ 1 db (slab T) := h₁.magnetic.sub h₂.magnetic
  have reg : ContDiffOn ℝ 1 (maxwellEnergy de db) (slab T) :=
    ((re.norm_sq ℝ).add (rb.norm_sq ℝ)).div_const 2
  have fl : ContDiffOn ℝ 1 (maxwellFlux de db) (Ioo 0 T ×ˢ (univ : Set Vec)) :=
    (contDiff_cross (k:=1)).contDiffOn.comp ((re.mono subpos).prodMk (rb.mono subpos))
      (fun _ _ => mem_univ _)
  have wc : ContinuousOn work (Icc 0 T ×ˢ (univ : Set Vec)) := by
    have cj : ContinuousOn dj (Icc 0 T ×ˢ (univ : Set Vec)) :=
      h₁.current.sub h₂.current
    change ContinuousOn (fun p => -dot (de p) (dj p)) _
    simp_rw [dot_eq_inner]
    apply ContinuousOn.neg
    exact continuous_inner.comp_continuousOn (re.continuousOn.prodMk cj)
  have vanished := localized_cone_energy (e:=maxwellEnergy de db) (S:=maxwellFlux de db)
    (r:=work) x₀ hd hT (reg.mono subpos) fl reg.continuousOn
    (fun t _ x => maxwellEnergy_nonneg de db (t,x))
    (fun t _ x => maxwellFlux_le de db (t,x))
    (fun t ht => wc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨⟨ht.1.le,ht.2.le⟩,mem_univ x⟩))
    (by
      intro t ht x
      by_cases hdist : ‖x-x₀‖ ≤ T+δ-t
      · have jj := equalJ t ⟨ht.1.le,ht.2.le⟩ x hdist
        simp [work,dj,jj,dot]
      · have hpos : 0 ≤ T+δ-t := by linarith [ht.2]
        have hsquare := (sq_lt_sq₀ hpos (norm_nonneg (x-x₀))).mpr (lt_of_not_ge hdist)
        have gzero : coneCutoff (T+δ) (δ^2) x₀ (t,x)=0 := by
          apply Real.smoothTransition.zero_of_nonpos
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsquare.le) (sq_nonneg δ)
        rw [gzero,zero_mul])
    (fun t ht x => difference_local h₁ h₂ ht x)
    (by intro x hx; simp [maxwellEnergy,de,db,hE x hx,hB x hx])
  change (‖s₁.E (T,x₀)-s₂.E (T,x₀)‖^2+‖s₁.B (T,x₀)-s₂.B (T,x₀)‖^2)/2=0 at vanished
  constructor
  · apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖s₁.B (T,x₀)-s₂.B (T,x₀)‖,norm_nonneg (s₁.E (T,x₀)-s₂.E (T,x₀))]
  · apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖s₁.E (T,x₀)-s₂.E (T,x₀)‖,norm_nonneg (s₁.B (T,x₀)-s₂.B (T,x₀))]


def reachable (S : Set Vec) (t : ℝ) (x : Vec) : Prop :=
  ∃ y ∈ S, dist y x ≤ t

theorem protected_probe {s₁ s₂ : Electromagnetic} {S : Set Vec} {T δ : ℝ} {probe : Vec}
    (h₁ : RegularOn s₁ T) (h₂ : RegularOn s₂ T) (hT : 0 ≤ T) (hd : 0 < δ)
    (hE : ∀ x ∈ closedBall probe (T+δ), s₁.E (0,x)=s₂.E (0,x))
    (hB : ∀ x ∈ closedBall probe (T+δ), s₁.B (0,x)=s₂.B (0,x))
    (currents : ∀ t ∈ Icc 0 T, ∀ x, ¬ reachable S t x → s₁.J (t,x)=s₂.J (t,x))
    (gap : ∀ y ∈ S, T+δ < dist y probe) :
    s₁.E (T,probe)=s₂.E (T,probe) ∧ s₁.B (T,probe)=s₂.B (T,probe) := by
  apply cone_agreement h₁ h₂ hT hd hE hB
  intro t ht x hx
  apply currents t ht x
  rintro ⟨y,hy,hyx⟩
  have hdist : dist x probe ≤ T+δ-t := by simpa [dist_eq_norm] using hx
  linarith [gap y hy, dist_triangle y x probe]

#print axioms localized_cone_energy
#print axioms cone_agreement
#print axioms protected_probe

end PlasmaBench.Window
