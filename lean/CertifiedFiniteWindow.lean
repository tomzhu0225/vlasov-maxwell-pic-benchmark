import CertifiedPulseReference

noncomputable section
open OAI.RVM MeasureTheory Set Filter Metric CertifiedCausalBox CertifiedCausalMonitor
open CertifiedExteriorRigidity CertifiedExteriorReference CertifiedBoxFlux CertifiedPulseReference
open scoped ContDiff Topology RealInnerProductSpace BigOperators

namespace CertifiedFiniteWindow
abbrev slab (T : ℝ) := Icc 0 T ×ˢ (univ : Set Vec)

structure RegularOn (s : Electromagnetic) (T : ℝ) : Prop where
  electric : ContDiffOn ℝ 1 s.E (slab T)
  magnetic : ContDiffOn ℝ 1 s.B (slab T)
  current : ContinuousOn s.J (slab T)
  ampere : ∀ t ∈ Ioo 0 T, ∀ x : Vec, deriv (fun u => s.E (u,x)) t-curl (fun y => s.B (t,y)) x = -s.J (t,x)
  faraday : ∀ t ∈ Ioo 0 T, ∀ x : Vec, deriv (fun u => s.B (u,x)) t+curl (fun y => s.E (t,y)) x = 0

theorem moment_continuous {s : Solution} {T : ℝ} (hs : EnergyPrefix s T) {w : Vec → Vec} (hw : Continuous w) :
    ContinuousOn (fun p : ℝ × Vec => ∫ v : Vec, s.f (p.1,p.2,v) • w v) (slab T) := by
  obtain ⟨K,hK,hzero⟩ := hs.compact
  apply continuousOn_integral_uniform_support (F:=fun z : (ℝ × Vec) × Vec => s.f (z.1.1,z.1.2,z.2) • w z.2) (hK.image continuous_snd)
  · have cf : ContinuousOn (fun z : (ℝ × Vec) × Vec => s.f (z.1.1,z.1.2,z.2)) (slab T ×ˢ univ) := by
      apply hs.f_smooth.continuousOn.comp (contDiff_reassociate (k:=1)).continuous.continuousOn
      intro z hz
      exact ⟨hz.1.1,mem_univ _⟩
    have cw : Continuous (fun z : (ℝ × Vec) × Vec => w z.2) := hw.comp continuous_snd
    exact cf.smul cw.continuousOn
  · intro p hp v hv
    have hf : s.f (p.1,p.2,v)=0 := by
      by_contra hn
      exact hv ⟨(p.2,v),hzero p.1 hp.1 (subset_tsupport _ hn),rfl⟩
    simp [hf]

theorem plasma_regular {s : Solution} {T : ℝ} (hs : EnergyPrefix s T) : RegularOn (liftFields s) T :=
  ⟨hs.E_smooth,hs.B_smooth,moment_continuous hs ((contDiff_velocity (k:=1)).continuous),
    fun t ht x => (hs.maxwell t ht x).1,fun t ht x => (hs.maxwell t ht x).2⟩

theorem restrict {s : Electromagnetic} {T t : ℝ} (ht : t≤T) (hs : RegularOn s T) : RegularOn s t := by
  have incl : slab t ⊆ slab T := Set.prod_mono (Icc_subset_Icc_right ht) Subset.rfl
  exact ⟨hs.electric.mono incl,hs.magnetic.mono incl,hs.current.mono incl,
    fun v hv x => hs.ampere v ⟨hv.1,hv.2.trans_le ht⟩ x,fun v hv x => hs.faraday v ⟨hv.1,hv.2.trans_le ht⟩ x⟩

theorem regular_on {s : Electromagnetic} (hs : Regular s) {T : ℝ} (hT : 0≤T) : RegularOn s T := by
  have incl : slab T ⊆ fieldHalfSpace := fun _ h => h.1.1
  exact ⟨hs.electric.mono incl,hs.magnetic.mono incl,hs.current T hT,
    fun v hv x => hs.ampere v hv.1 x,fun v hv x => hs.faraday v hv.1 x⟩
theorem cone_local {e r : ℝ × Vec → ℝ} {S : ℝ × Vec → Vec} {T δ : ℝ} (x₀ : Vec) (hδ : 0 < δ)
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

theorem difference_local {s₁ s₂ : Electromagnetic}
    {T : ℝ} (h₁ : RegularOn s₁ T) (h₂ : RegularOn s₂ T) {t : ℝ} (ht : t∈Ioo 0 T) (x : Vec) :
    deriv (fun r => (‖s₁.E (r,x)-s₂.E (r,x)‖^2+‖s₁.B (r,x)-s₂.B (r,x)‖^2)/2) t +
      divergence (fun y => cross (s₁.E (t,y)-s₂.E (t,y)) (s₁.B (t,y)-s₂.B (t,y))) x =
        -dot (s₁.E (t,x)-s₂.E (t,x))
          (s₁.J (t,x)-s₂.J (t,x)) := by
  have hE₁ := EnergyPrefix.differentiable_field h₁.electric ht x
  have hB₁ := EnergyPrefix.differentiable_field h₁.magnetic ht x
  have hE₂ := EnergyPrefix.differentiable_field h₂.electric ht x
  have hB₂ := EnergyPrefix.differentiable_field h₂.magnetic ht x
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


theorem exterior_agreement {s₁ s₂ : Electromagnetic}
    {T R : ℝ} (h₁ : RegularOn s₁ T) (h₂ : RegularOn s₂ T) (hT : 0 ≤ T)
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
  have vanished := cone_local (e:=maxwellEnergy de db) (S:=maxwellFlux de db)
    (r:=work) x₀ hd hT (reg.mono subpos) fl reg.continuousOn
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
    (fun t ht x => difference_local h₁ h₂ ht x)
    (by intro x; simp [maxwellEnergy,de,db,hE x,hB x])
  change (‖s₁.E (T,x₀)-s₂.E (T,x₀)‖^2+‖s₁.B (T,x₀)-s₂.B (T,x₀)‖^2)/2=0 at vanished
  constructor
  · apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖s₁.B (T,x₀)-s₂.B (T,x₀)‖,norm_nonneg (s₁.E (T,x₀)-s₂.E (T,x₀))]
  · apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖s₁.E (T,x₀)-s₂.E (T,x₀)‖,norm_nonneg (s₁.B (T,x₀)-s₂.B (T,x₀))]


private theorem time_derivative {e : ℝ × Vec → ℝ} {p : Four}
    (he : DifferentiableAt ℝ e (unpack p)) :
    fderiv ℝ (e ∘ unpack) p (Pi.single (0:Fin 4) 1)=deriv (fun t => e (t,(unpack p).2)) (p 0) := by
  rw [fderiv_comp p he unpack.differentiableAt,unpack.fderiv]
  change fderiv ℝ e (unpack p) (unpack (Pi.single (0:Fin 4) 1))=_
  rw [unpack_time_basis]
  exact (he.hasFDerivAt.comp_hasDerivAt (p 0)
    ((hasDerivAt_id (p 0)).prodMk (hasDerivAt_const (p 0) (unpack p).2))).deriv.symm

private theorem space_derivative {S : Field} {p : Four} (j : Fin 3)
    (hS : DifferentiableAt ℝ S (unpack p)) :
    fderiv ℝ (fun y => S (unpack y) j) p (Pi.single j.succ 1)=
      spatialPartial (fun y => S (p 0,y) j) (unpack p).2 j := by
  let coordinate := PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) j
  have hq := coordinate.differentiableAt.comp (unpack p) hS
  change fderiv ℝ ((coordinate ∘ S) ∘ unpack) p (Pi.single j.succ 1)=
    fderiv ℝ ((coordinate ∘ S) ∘ (fun y : Vec => (p 0,y))) (unpack p).2 (basis j)
  have hp : HasFDerivAt (fun y : Vec => (p 0,y))
      ((0 : Vec →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec)) (unpack p).2 :=
    (hasFDerivAt_const (p 0) (unpack p).2).prodMk (hasFDerivAt_id _)
  have tail : HasFDerivAt ((coordinate ∘ S) ∘ (fun y : Vec => (p 0,y)))
      ((fderiv ℝ (coordinate ∘ S) (unpack p)).comp
        ((0 : Vec →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec))) (unpack p).2 :=
    hq.hasFDerivAt.comp (unpack p).2 hp
  rw [fderiv_comp p hq unpack.differentiableAt,unpack.fderiv,tail.fderiv]
  change fderiv ℝ (coordinate ∘ S) (unpack p) (unpack (Pi.single j.succ 1))=_
  rw [unpack_space_basis]
  rfl

theorem box_balance (e : ℝ × Vec → ℝ) (S : Field) {T a : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a)
    (ec : ContinuousOn e (Icc 0 T ×ˢ (univ : Set Vec)))
    (sc : ContinuousOn S (Icc 0 T ×ˢ (univ : Set Vec)))
    (ed : ∀ p : ℝ × Vec, p.1 ∈ Ioo 0 T → DifferentiableAt ℝ e p)
    (sd : ∀ p : ℝ × Vec, p.1 ∈ Ioo 0 T → DifferentiableAt ℝ S p)
    (balance : ∀ t : ℝ, t ∈ Ioo 0 T → ∀ x : Vec,
      deriv (fun u => e (u,x)) t+divergence (fun y => S (t,y)) x=0) :
    (∫ x in cube a, e (T,x))-(∫ x in cube a, e (0,x))= -surface S T a := by
  let l := lowerCorner a
  let h := upperCorner T a
  let f := fourCurrent e S
  let D := fun (i : Fin 4) (p : Four) =>
    if p 0∈Ioo 0 T then fderiv ℝ (f i) p else (0 : Four →L[ℝ] ℝ)
  have corners : l ≤ h := by intro i; cases i using Fin.cases <;> simp [l,h,lowerCorner,upperCorner,hT,ha]
  have maps : MapsTo unpack (Icc l h) (Icc 0 T ×ˢ (univ : Set Vec)) := by
    intro p hp;exact ⟨⟨hp.1 0,hp.2 0⟩,mem_univ _⟩
  have cf (i : Fin 4) : ContinuousOn (f i) (Icc l h) := by
    cases i using Fin.cases with
    | zero => exact ec.comp unpack.continuous.continuousOn maps
    | succ j =>
      exact (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) j).continuous.comp_continuousOn
        (sc.comp unpack.continuous.continuousOn maps)
  have df (p : Four) (hp : p 0 ∈ Ioo 0 T) (i : Fin 4) : HasFDerivAt (f i) (D i p) p := by
    simp only [D,ite_eq_left hp]
    apply DifferentiableAt.hasFDerivAt
    cases i using Fin.cases with
    | zero => exact (ed (unpack p) hp).comp p unpack.differentiableAt
    | succ j =>
      exact (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) j).differentiableAt.comp p
        ((sd (unpack p) hp).comp p unpack.differentiableAt)
  have div0 (p : Four) : (∑ i : Fin 4, D i p (Pi.single i 1))=0 := by
    by_cases hp : p 0∈Ioo 0 T
    · rw [Fin.sum_univ_succ]
      simp only [D,ite_eq_left hp]
      simp [f,fourCurrent]
      rw [time_derivative (ed _ hp)]
      simp_rw [space_derivative _ (sd _ hp)]
      exact balance (p 0) hp (unpack p).2
    · simp only [D,ite_eq_right hp]
      simp
  have hi : IntegrableOn (fun p => ∑ i, D i p (Pi.single i 1)) (Icc l h) := by
    simp_rw [div0];exact integrableOn_zero
  have gauss := integral_divergence_of_hasFDerivAt_off_countable' l h corners f D ∅ countable_empty cf
    (fun p hp i => df p (hp.1 0 (mem_univ _)) i) hi
  simp_rw [div0] at gauss
  rw [integral_zero,Fin.sum_univ_succ] at gauss
  change 0=faceDifference l h 0 (e ∘ unpack)+surface S T a at gauss
  rw [show faceDifference l h 0 (e ∘ unpack)=_ from time_face e T a] at gauss
  linarith

theorem support_on {s : Solution} {T R : ℝ} (pref : EnergyPrefix s T) (hT : 0 < T) (hE : ContDiffOn ℝ 2 s.E (Icc 0 T ×ˢ (univ : Set Vec)))
    (hB : ContDiffOn ℝ 2 s.B (Icc 0 T ×ˢ (univ : Set Vec)))
    (hinit : ∀ z : Phase, s.f (0,z) ≠ 0 → ‖z.1‖ ≤ R) {t : ℝ} (ht : t ∈ Icc 0 T)
    (z : Phase) (hz : s.f (t,z) ≠ 0) : ‖z.1‖ ≤ R+t := by
  obtain ⟨F⟩ := exists_phaseFlowOn hT hE hB
  obtain ⟨label,hit⟩ := (F.bijective t ht).2 z
  change F.flow label t=z at hit
  have moved := F.transport pref.f_smooth pref.vlasov ht label
  rw [hit] at moved
  have origin := hinit label (fun h => hz (moved.trans h))
  have travel := (F.position_lipschitz label).dist_le_mul t ht 0 ⟨le_rfl,hT.le⟩
  simp only [hit,F.initial,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at travel
  have triangle := dist_triangle z.1 label.1 (0:Vec)
  rw [dist_zero_right,dist_zero_right] at triangle
  linarith

theorem finite_record {s : Solution} {T t a : ℝ} (hs : EnergyPrefix s T) (ht : t∈Icc 0 T)
    (support : ∀ z : Phase, s.f (t,z)≠0 → ‖z.1‖≤a) :
    observed s t a = (∫ x in cube a, CertifiedCausalBox.field s t x)+∫ x : Vec, particleEnergy s (t,x) := by
  have ie : Integrable (CertifiedCausalBox.field s t) :=
    ((EnergyPrefix.prefix_integrable_norm_sq hs.E_L2 ht).add (EnergyPrefix.prefix_integrable_norm_sq hs.B_L2 ht)).div_const 2
  have ip := EnergyPrefix.particle_energy_integrable hs ht
  have zero (x : Vec) (hx : x ∉ cube a) : particleEnergy s (t,x)=0 := by
    have no (v : Vec) : s.f (t,x,v)=0 := by
      by_contra hh
      exact hx (fun i => (show |x i|≤‖x‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i).trans (support (x,v) hh))
    simp [particleEnergy,no]
  change (∫ x in cube a, CertifiedCausalBox.field s t x + particleEnergy s (t,x)) = _
  rw [integral_add ie.integrableOn ip.integrableOn,setIntegral_eq_integral_of_forall_compl_eq_zero zero]

theorem finite_drift {s : Solution} {T a t : ℝ} (hs : EnergyPrefix s T) (hT : 0<T)
    (hE : ContDiffOn ℝ 2 s.E (slab T)) (hB : ContDiffOn ℝ 2 s.B (slab T)) (ht : t∈Icc 0 T)
    (h0 : ∀ z : Phase, s.f (0,z)≠0 → ‖z.1‖≤a) (h1 : ∀ z : Phase, s.f (t,z)≠0 → ‖z.1‖≤a) :
    observedKinetic s t a-observedKinetic s 0 a=observed s t a-observed s 0 a := by
  obtain ⟨F⟩ := exists_phaseFlowOn hT hE hB
  have nc : count s t=count s 0 := F.transport_integral hs.f_smooth hs.vlasov ht
  have hz : (0:ℝ)∈Icc 0 T := ⟨le_rfl,hT.le⟩
  simp only [observedKinetic,kinetic_subtracts_rest hs ht,kinetic_subtracts_rest hs hz,
    finite_record hs ht h1,finite_record hs hz h0,nc]
  ring
theorem slab_readout {s : Solution} {T R a : ℝ} (hs : EnergyPrefix s T)
    {u : Electromagnetic} (hu : RegularOn u T) (hT : 0 < T) (ha : 0 ≤ a)
    (smoothE : ContDiffOn ℝ 2 s.E (Icc 0 T ×ˢ (univ : Set Vec)))
    (smoothB : ContDiffOn ℝ 2 s.B (Icc 0 T ×ˢ (univ : Set Vec)))
    (hE : ∀ x, s.E (0,x)=u.E (0,x)) (hB : ∀ x, s.B (0,x)=u.B (0,x))
    (h₀ : ∀ z : Phase, s.f (0,z) ≠ 0 → ‖z.1‖ ≤ R)
    (refJ : ∀ t ∈ Icc 0 T, ∀ x : Vec, R+t < ‖x‖ → u.J (t,x)=0)
    (gap : R+T < a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    observedKinetic s t a-observedKinetic s 0 a= -surface (maxwellFlux u.E u.B) t a := by
  have support := fun v (hv : v ∈ Icc 0 T) => support_on hs hT smoothE smoothB h₀ hv
  have r0 : R ≤ a := by linarith
  have rt : R+t ≤ a := by linarith [ht.2]
  have dr := finite_drift hs hT smoothE smoothB ht (fun z hz => (h₀ z hz).trans r0)
    (fun z hz => (support t ht z hz).trans rt)
  have incl : slab t ⊆ slab T := Set.prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl
  have fluxc : ContinuousOn (totalFlux s) (slab T) :=
    ((contDiff_cross (k:=1)).continuous.comp_continuousOn (hs.E_smooth.continuousOn.prodMk hs.B_smooth.continuousOn)).add
      (moment_continuous hs continuous_id)
  have interior {p : ℝ × Vec} (hp : p.1∈Ioo 0 t) : Ioo 0 T ×ˢ (univ : Set Vec) ∈ 𝓝 p :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hp.1,hp.2.trans_le ht.2⟩,mem_univ _⟩
  have energy := box_balance (totalEnergy s) (totalFlux s) ht.1 ha
    (hs.total_energy_continuous_slab.mono incl) (fluxc.mono incl)
    (fun p hp => (hs.total_energy_regular.contDiffAt (interior (p:=p) hp)).differentiableAt (by simp))
    (fun p hp => (hs.total_flux_regular.contDiffAt (interior (p:=p) hp)).differentiableAt (by simp))
    (fun _ hv x => hs.local_energy_conservation ⟨hv.1,hv.2.trans_le ht.2⟩ x)
  have agreement : surface (totalFlux s) t a=surface (maxwellFlux u.E u.B) t a := by
    apply surface_congr ha
    intro v hv x j hx
    have vT : v ∈ Icc 0 T := ⟨hv.1,hv.2.trans ht.2⟩
    have hb : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    have away : R+v < ‖x‖ := by linarith [vT.2]
    have eh := exterior_agreement (restrict vT.2 (plasma_regular hs)) (restrict vT.2 hu) hv.1 hE hB
      (fun b ht z hz => (current_outside (support b ⟨ht.1,ht.2.trans vT.2⟩) hz).trans
        (refJ b ⟨ht.1,ht.2.trans vT.2⟩ z hz).symm) away
    have noParticles (w : Vec) : s.f (v,x,w)=0 := by
      by_contra h
      exact (not_le.mpr away) (support v vT (x,w) h)
    change s.E (v,x)=u.E (v,x) ∧ s.B (v,x)=u.B (v,x) at eh
    simp [totalFlux,maxwellFlux,eh.1,eh.2,particleFlux,noParticles]
  rw [dr]
  exact energy.trans (congrArg Neg.neg agreement)


end CertifiedFiniteWindow
