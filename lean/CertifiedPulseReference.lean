import CertifiedRigidMaxwell
import CertifiedBoxFlux

noncomputable section
open Set MeasureTheory OAI.RVM CertifiedExteriorReference CertifiedRigidMaxwell
open CertifiedCausalMonitor CertifiedBoxFlux
open scoped ContDiff BigOperators RealInnerProductSpace
namespace CertifiedPulseReference

def vacuum (B₀ : Vec → Vec) : Electromagnetic :=
  ⟨freeMaxwellElectric (fun _ => 0) B₀, freeMaxwellMagnetic (fun _ => 0) B₀, fun _ => 0⟩

theorem vacuum_regular {B₀ : Vec → Vec} (smooth : ContDiff ℝ ∞ B₀)
    (finite : MemLp B₀ 2 volume) (solenoidal : ∀ x, divergence B₀ x=0) :
    Regular (vacuum B₀) ∧ (∀ x, (vacuum B₀).E (0,x)=0 ∧ (vacuum B₀).B (0,x)=B₀ x) := by
  obtain ⟨he,hb,initial,_,_,evolution⟩ := freeMaxwell_evolution
    (E₀:=fun _ : Vec => (0:Vec)) contDiff_const smooth MemLp.zero' finite solenoidal
  refine ⟨⟨(he.of_le (by simp)).contDiffOn,(hb.of_le (by simp)).contDiffOn,
    fun _ _ => continuousOn_const,?_,?_⟩,initial⟩
  · intro t ht x
    have h := (evolution t ht.le x).1
    rw [← deriv_slice_eq_dirD (he.differentiable (by simp)),spaceCurl_slice (hb.differentiable (by simp))] at h
    change deriv (fun u => freeMaxwellElectric (fun _ => 0) B₀ (u,x)) t-
      curl (fun y => freeMaxwellMagnetic (fun _ => 0) B₀ (t,y)) x= -0
    simp [h]
  · intro t ht x
    have h := (evolution t ht.le x).2.1
    rw [← deriv_slice_eq_dirD (hb.differentiable (by simp)),spaceCurl_slice (he.differentiable (by simp))] at h
    change deriv (fun u => freeMaxwellMagnetic (fun _ => 0) B₀ (u,x)) t+
      curl (fun y => freeMaxwellElectric (fun _ => 0) B₀ (t,y)) x=0
    simp [h]

def plus (u v : Electromagnetic) : Electromagnetic :=
  ⟨fun p => u.E p+v.E p,fun p => u.B p+v.B p,fun p => u.J p+v.J p⟩

private theorem curl_sum {F G : Vec → Vec} {x : Vec} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    curl (fun y => F y+G y) x=curl F x+curl G x := by
  have h (i : Fin 3) : fderiv ℝ (fun y => F y i+G y i) x=
      fderiv ℝ (fun y => F y i) x+fderiv ℝ (fun y => G y i) x := by
    exact fderiv_add ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp x hF)
      ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp x hG)
  ext i
  fin_cases i <;> simp [curl,spatialPartial,h,PiLp.add_apply] <;> ring

theorem plus_regular {u v : Electromagnetic} (hu : Regular u) (hv : Regular v) : Regular (plus u v) := by
  refine ⟨hu.electric.add hv.electric,hu.magnetic.add hv.magnetic,
    fun T hT => (hu.current T hT).add (hv.current T hT),?_,?_⟩
  · intro t ht x
    have ue := field_differentiableAt_positive hu.electric ht x
    have ve := field_differentiableAt_positive hv.electric ht x
    have ub := field_differentiableAt_positive hu.magnetic ht x
    have vb := field_differentiableAt_positive hv.magnetic ht x
    change deriv ((fun a => u.E (a,x))+(fun a => v.E (a,x))) t-
      curl (fun y => u.B (t,y)+v.B (t,y)) x= -(u.J (t,x)+v.J (t,x))
    have time {F : Field} (h : DifferentiableAt ℝ F (t,x)) :
        DifferentiableAt ℝ (fun a => F (a,x)) t := h.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
    have space {F : Field} (h : DifferentiableAt ℝ F (t,x)) :
        DifferentiableAt ℝ (fun y => F (t,y)) x := h.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
    rw [deriv_add (time ue) (time ve),curl_sum (space ub) (space vb)]
    linear_combination (norm:=abel) hu.ampere t ht x + hv.ampere t ht x
  · intro t ht x
    have ue := field_differentiableAt_positive hu.electric ht x
    have ve := field_differentiableAt_positive hv.electric ht x
    have ub := field_differentiableAt_positive hu.magnetic ht x
    have vb := field_differentiableAt_positive hv.magnetic ht x
    change deriv ((fun a => u.B (a,x))+(fun a => v.B (a,x))) t+
      curl (fun y => u.E (t,y)+v.E (t,y)) x=0
    have time {F : Field} (h : DifferentiableAt ℝ F (t,x)) :
        DifferentiableAt ℝ (fun a => F (a,x)) t := h.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
    have space {F : Field} (h : DifferentiableAt ℝ F (t,x)) :
        DifferentiableAt ℝ (fun y => F (t,y)) x := h.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
    rw [deriv_add (time ub) (time vb),curl_sum (space ue) (space ve)]
    linear_combination (norm:=abel) hu.faraday t ht x + hv.faraday t ht x

theorem source_gauss {g : Vec → Vec} (hg : Differentiable ℝ g) (b x : Vec) :
    source g b x=divergence (fun y => electricOp b (g y)) x := by
  have component (i : Fin 3) : spatialPartial (fun y => electricOp b (g y) i) x i=
      electricOp b (fderiv ℝ g x (basis i)) i := by
    let co := PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i
    have d := co.hasFDerivAt.comp x ((electricOp b).hasFDerivAt.comp x (hg x).hasFDerivAt)
    change fderiv ℝ (co ∘ electricOp b ∘ g) x (basis i)=_
    rw [d.fderiv]
    rfl
  have exp (i : Fin 3) : fderiv ℝ g x b i=∑ j : Fin 3, b j*fderiv ℝ g x (basis j) i :=
    clm_sum_basis ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).comp (fderiv ℝ g x)) b
  change _=∑ i : Fin 3, spatialPartial (fun y => electricOp b (g y) i) x i
  simp_rw [component]
  simp [source,charge,electric_apply,dot,exp,Fin.sum_univ_three,
    PiLp.add_apply,PiLp.neg_apply,PiLp.smul_apply]
  ring

theorem translate_support {g : Vec → Vec} {b : Vec} {R t : ℝ} (speed : ‖b‖≤1)
    (support : ∀ y : Vec, R<‖y‖ → source g b y=0) (ht : 0≤t) (x : Vec) (hx : R+t<‖x‖) :
    (field g b).J (t,x)=0 := by
  have ub := norm_add_le (x-t • b) (t • b)
  simp only [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at ub
  have step := mul_le_mul_of_nonneg_left speed ht
  change source g b (x-t • b) • b=0
  rw [support _ (by linarith),zero_smul]

def comparison (phi : Vec → ℝ) (b : Vec) (B₀ : Vec → Vec) : Electromagnetic :=
  plus (field (gradient phi) b) (vacuum B₀)

theorem comparison_readout {phi : Vec → ℝ} (hphi : ContDiff ℝ ∞ phi) {b : Vec} (speed : ‖b‖≤1)
    {B₀ : Vec → Vec} (hb : ContDiff ℝ ∞ B₀) (finite : MemLp B₀ 2 volume) (div0 : ∀ x, divergence B₀ x=0)
    {d : Datum} {s : Solution} (hs : Classical d s) {T R a : ℝ} (hT : 0<T) (ha : 0≤a)
    (smoothE : ContDiffOn ℝ 2 s.E (Icc 0 T ×ˢ (univ : Set Vec)))
    (smoothB : ContDiffOn ℝ 2 s.B (Icc 0 T ×ˢ (univ : Set Vec)))
    (e0 : ∀ x, s.E (0,x)=electricOp b (gradient phi x))
    (b0 : ∀ x, s.B (0,x)=magneticOp b (gradient phi x)+B₀ x)
    (h₀ : ∀ z : Phase, s.f (0,z)≠0 → ‖z.1‖≤R)
    (support : ∀ x : Vec, R<‖x‖ → divergence (fun y => electricOp b (gradient phi y)) x=0)
    (gap : R+T<a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    observedKinetic s t a-observedKinetic s 0 a=
      -surface (maxwellFlux (comparison phi b B₀).E (comparison phi b B₀).B) t a := by
  obtain ⟨reg,ini⟩ := vacuum_regular hb finite div0
  apply physical_boundary_flux hs (plus_regular (gradient_regular hphi b) reg) hT ha smoothE smoothB
  · intro x
    change s.E (0,x)=translating (electricOp b) (gradient phi) b (0,x)+(vacuum B₀).E (0,x)
    simpa [translating,displacement,(ini x).1] using e0 x
  · intro x
    change s.B (0,x)=translating (magneticOp b) (gradient phi) b (0,x)+(vacuum B₀).B (0,x)
    simpa [translating,displacement,(ini x).2] using b0 x
  · exact h₀
  · intro v hv x hx
    change (field (gradient phi) b).J (v,x)+0=0
    rw [add_zero]
    exact translate_support speed (fun y hy => (source_gauss ((contDiff_gradient hphi).differentiable
      (by simp)) b y).trans (support y hy)) hv.1 x hx
  · exact gap
  · exact ht

end CertifiedPulseReference
