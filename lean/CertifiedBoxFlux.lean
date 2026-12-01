import CertifiedExteriorReference
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

noncomputable section
open Set MeasureTheory OAI.RVM CertifiedCausalBox CertifiedCausalMonitor
open CertifiedExteriorRigidity CertifiedExteriorReference
open scoped ContDiff BigOperators
namespace CertifiedBoxFlux

abbrev Four := Fin 4 → ℝ
abbrev Three := Fin 3 → ℝ
def unpack : Four →L[ℝ] (ℝ × Vec) :=
  (ContinuousLinearMap.proj (0:Fin 4)).prod
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 3 => ContinuousLinearMap.proj i.succ))

theorem unpack_apply (p : Four) : unpack p=(p 0,WithLp.toLp 2 (fun i : Fin 3 => p i.succ)) := rfl

theorem unpack_time_basis : unpack (Pi.single (0:Fin 4) (1:ℝ))=(1,0) := by
  rw [unpack_apply]
  apply Prod.ext
  · simp
  · ext i
    simp

theorem unpack_space_basis (i : Fin 3) : unpack (Pi.single i.succ (1:ℝ))=(0,basis i) := by
  rw [unpack_apply]
  apply Prod.ext
  · simp
  · ext j
    by_cases h : j=i
    · subst j; simp [basis]
    · simp [basis,h]

def fourCurrent (e : ℝ × Vec → ℝ) (S : Field) (i : Fin 4) : Four → ℝ :=
  Fin.cases (e ∘ unpack) (fun j p => S (unpack p) j) i

def lowerCorner (a : ℝ) : Four := Fin.cons 0 (fun _ => -a)
def upperCorner (T a : ℝ) : Four := Fin.cons T (fun _ => a)

def faceDifference (lo hi : Four) (j : Fin 4) (f : Four → ℝ) : ℝ :=
  (∫ w in Icc (lo ∘ j.succAbove) (hi ∘ j.succAbove), f (j.insertNth (hi j) w))-
    ∫ w in Icc (lo ∘ j.succAbove) (hi ∘ j.succAbove), f (j.insertNth (lo j) w)

def surface (S : Field) (T a : ℝ) : ℝ :=
  ∑ j : Fin 3, faceDifference (lowerCorner a) (upperCorner T a) j.succ
    (fun p => S (unpack p) j)

private theorem derivative_time {e : ℝ × Vec → ℝ} {p : Four}
    (he : DifferentiableAt ℝ e (unpack p)) :
    fderiv ℝ (e ∘ unpack) p (Pi.single (0:Fin 4) 1)=deriv (fun t => e (t,(unpack p).2)) (p 0) := by
  rw [fderiv_comp p he unpack.differentiableAt,unpack.fderiv]
  change fderiv ℝ e (unpack p) (unpack (Pi.single (0:Fin 4) 1))=_
  rw [unpack_time_basis]
  exact (he.hasFDerivAt.comp_hasDerivAt (p 0)
    ((hasDerivAt_id (p 0)).prodMk (hasDerivAt_const (p 0) (unpack p).2))).deriv.symm

private theorem derivative_space {S : Field} {p : Four} (j : Fin 3)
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

private theorem flat_cube (a : ℝ) : (WithLp.toLp 2 : Three → Vec) ⁻¹' cube a=
    Icc (fun _ : Fin 3 => -a) (fun _ : Fin 3 => a) := by
  ext v
  change (∀ i, |v i| ≤ a) ↔ (∀ i, -a ≤ v i) ∧ ∀ i, v i ≤ a
  exact ⟨fun h => ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩,
    fun h i => abs_le.mpr ⟨h.1 i,h.2 i⟩⟩

theorem time_face (e : ℝ × Vec → ℝ) (T a : ℝ) :
    faceDifference (lowerCorner a) (upperCorner T a) 0 (e ∘ unpack)=
      (∫ x in cube a, e (T,x))-∫ x in cube a, e (0,x) := by
  have H (u : ℝ) := (PiLp.volume_preserving_toLp (Fin 3)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 Three).measurableEmbedding (fun x : Vec => e (u,x)) (cube a)
  simp only [flat_cube] at H
  unfold faceDifference
  convert congrArg₂ (fun x y : ℝ => x-y) (H T) (H 0) using 1
  simp [lowerCorner,upperCorner,Function.comp_def,unpack_apply]

theorem space_time_balance (e : ℝ × Vec → ℝ) (S : Field) {T a : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a)
    (ec : ContinuousOn e (Icc 0 T ×ˢ (univ : Set Vec)))
    (sc : ContinuousOn S (Icc 0 T ×ˢ (univ : Set Vec)))
    (ed : ∀ p : ℝ × Vec, 0 < p.1 → DifferentiableAt ℝ e p)
    (sd : ∀ p : ℝ × Vec, 0 < p.1 → DifferentiableAt ℝ S p)
    (balance : ∀ t : ℝ, 0 < t → ∀ x : Vec,
      deriv (fun u => e (u,x)) t+divergence (fun y => S (t,y)) x=0) :
    (∫ x in cube a, e (T,x))-(∫ x in cube a, e (0,x))= -surface S T a := by
  let l := lowerCorner a
  let h := upperCorner T a
  let f := fourCurrent e S
  let D := fun (i : Fin 4) (p : Four) =>
    if 0 < p 0 then fderiv ℝ (f i) p else (0 : Four →L[ℝ] ℝ)
  have corners : l ≤ h := by intro i; cases i using Fin.cases <;> simp [l,h,lowerCorner,upperCorner,hT,ha]
  have maps : MapsTo unpack (Icc l h) (Icc 0 T ×ˢ (univ : Set Vec)) := by
    intro p hp;exact ⟨⟨hp.1 0,hp.2 0⟩,mem_univ _⟩
  have cf (i : Fin 4) : ContinuousOn (f i) (Icc l h) := by
    cases i using Fin.cases with
    | zero => exact ec.comp unpack.continuous.continuousOn maps
    | succ j =>
      exact (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) j).continuous.comp_continuousOn
        (sc.comp unpack.continuous.continuousOn maps)
  have df (p : Four) (hp : 0 < p 0) (i : Fin 4) : HasFDerivAt (f i) (D i p) p := by
    simp [D,hp]
    apply DifferentiableAt.hasFDerivAt
    cases i using Fin.cases with
    | zero => exact (ed (unpack p) hp).comp p unpack.differentiableAt
    | succ j =>
      exact (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) j).differentiableAt.comp p
        ((sd (unpack p) hp).comp p unpack.differentiableAt)
  have div0 (p : Four) : (∑ i : Fin 4, D i p (Pi.single i 1))=0 := by
    by_cases hp : 0 < p 0
    · rw [Fin.sum_univ_succ]
      simp [D,hp,f,fourCurrent]
      rw [derivative_time (ed _ hp)]
      simp_rw [derivative_space _ (sd _ hp)]
      exact balance (p 0) hp (unpack p).2
    · simp [D,hp]
  have hi : IntegrableOn (fun p => ∑ i, D i p (Pi.single i 1)) (Icc l h) := by
    simp_rw [div0];exact integrableOn_zero
  have gauss := integral_divergence_of_hasFDerivAt_off_countable' l h corners f D ∅ countable_empty cf
    (fun p hp i => df p ((hp.1 0 (mem_univ _)).1) i) hi
  simp_rw [div0] at gauss
  rw [integral_zero,Fin.sum_univ_succ] at gauss
  change 0=faceDifference l h 0 (e ∘ unpack)+surface S T a at gauss
  rw [show faceDifference l h 0 (e ∘ unpack)=_ from time_face e T a] at gauss
  linarith

theorem surface_congr {S Q : Field} {T a : ℝ} (ha : 0 ≤ a)
    (equal : ∀ t ∈ Icc 0 T, ∀ x : Vec, ∀ j : Fin 3, |x j|=a → S (t,x) j=Q (t,x) j) :
    surface S T a=surface Q T a := by
  unfold surface
  apply Finset.sum_congr rfl
  intro j _
  let lo := lowerCorner a
  let hi := upperCorner T a
  have one (v : ℝ) (hv : |v|=a) :
      (∫ w in Icc (lo ∘ j.succ.succAbove) (hi ∘ j.succ.succAbove),
        S (unpack (j.succ.insertNth v w)) j)=
      ∫ w in Icc (lo ∘ j.succ.succAbove) (hi ∘ j.succ.succAbove),
        Q (unpack (j.succ.insertNth v w)) j := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro w hw
    have htime : (j.succ.insertNth v w : Four) 0=w 0 := by
      simpa only [Fin.succ_succAbove_zero] using Fin.insertNth_apply_succAbove (α:=fun _ : Fin 4 => ℝ) j.succ v w (0:Fin 3)
    apply equal
    · change (j.succ.insertNth v w : Four) 0 ∈ Icc 0 T
      rw [htime]
      change 0 ≤ w 0 ∧ w 0 ≤ T
      simpa only [lo,hi,Function.comp_apply,Fin.succ_succAbove_zero,lowerCorner,upperCorner,
        Fin.cons_zero] using And.intro (hw.1 0) (hw.2 0)
    · change |(j.succ.insertNth v w : Four) j.succ|=a
      rw [Fin.insertNth_apply_same,hv]
  change _-_=_-_
  exact congrArg₂ (fun x y : ℝ => x-y) (one a (abs_of_nonneg ha))
    (one (-a) (by rw [abs_neg,abs_of_nonneg ha]))

theorem physical_boundary_flux {d : Datum} {s : Solution} (hs : Classical d s)
    {u : Electromagnetic} (hu : Regular u) {T R a : ℝ} (hT : 0 < T) (ha : 0 ≤ a)
    (smoothE : ContDiffOn ℝ 2 s.E (Icc 0 T ×ˢ (univ : Set Vec)))
    (smoothB : ContDiffOn ℝ 2 s.B (Icc 0 T ×ˢ (univ : Set Vec)))
    (hE : ∀ x, s.E (0,x)=u.E (0,x)) (hB : ∀ x, s.B (0,x)=u.B (0,x))
    (h₀ : ∀ z : Phase, s.f (0,z) ≠ 0 → ‖z.1‖ ≤ R)
    (refJ : ∀ t ∈ Icc 0 T, ∀ x : Vec, R+t < ‖x‖ → u.J (t,x)=0)
    (gap : R+T < a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    observedKinetic s t a-observedKinetic s 0 a= -surface (maxwellFlux u.E u.B) t a := by
  have support := fun v (hv : v ∈ Icc 0 T) => classical_spatial_support hs hT smoothE smoothB h₀ hv
  have r0 : R ≤ a := by linarith
  have rt : R+t ≤ a := by linarith [ht.2]
  have dr := same_drift hs hT smoothE smoothB ht (fun z hz => (h₀ z hz).trans r0)
    (fun z hz => (support t ht z hz).trans rt)
  have energy := space_time_balance (totalEnergy s) (totalFlux s) ht.1 ha
    (classical_total_energy_continuous_slab hs ht.1) (classical_total_flux_continuous_slab hs ht.1)
    (fun p hp => ((classical_total_energy_regular hs).differentiableOn (by simp) p ⟨hp,mem_univ _⟩).differentiableAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩))
    (fun p hp => ((classical_total_flux_regular hs).differentiableOn (by simp) p ⟨hp,mem_univ _⟩).differentiableAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩))
    (fun _ hv x => classical_local_energy_conservation hs hv x)
  have agreement : surface (totalFlux s) t a=surface (maxwellFlux u.E u.B) t a := by
    apply surface_congr ha
    intro v hv x j hx
    have vT : v ∈ Icc 0 T := ⟨hv.1,hv.2.trans ht.2⟩
    have hb : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    have away : R+v < ‖x‖ := by linarith [vT.2]
    have eh := reference_fields_agree (lift_regular hs) hu hv.1 hE hB
      (fun b ht z hz => (current_outside (support b ⟨ht.1,ht.2.trans vT.2⟩) hz).trans
        (refJ b ⟨ht.1,ht.2.trans vT.2⟩ z hz).symm) away
    have noParticles (w : Vec) : s.f (v,x,w)=0 := by
      by_contra h
      exact (not_le.mpr away) (support v vT (x,w) h)
    change s.E (v,x)=u.E (v,x) ∧ s.B (v,x)=u.B (v,x) at eh
    simp [totalFlux,maxwellFlux,eh.1,eh.2,particleFlux,noParticles]
  rw [dr]
  exact energy.trans (congrArg Neg.neg agreement)

end CertifiedBoxFlux
