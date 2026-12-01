import CertifiedCausalBox
import OAI.Analysis.VlasovMaxwell.Geometry.ArrivalDomain

noncomputable section
open Set MeasureTheory Filter OAI.RVM CertifiedCausalBox
open scoped Topology BigOperators ContDiff
namespace CertifiedCausalMonitor

def count (s : Solution) (t : ℝ) : ℝ := ∫ z : Phase, s.f (t,z)
def kinetic (s : Solution) (t : ℝ) : ℝ := ∫ z : Phase, (q z.2-1)*s.f (t,z)

theorem phase_count_conserved {d : Datum} {s : Solution} (hs : Classical d s)
    {T : ℝ} (hT : 0 < T) (hE : ContDiffOn ℝ 2 s.E (Icc 0 T ×ˢ (univ : Set Vec)))
    (hB : ContDiffOn ℝ 2 s.B (Icc 0 T ×ˢ (univ : Set Vec))) {t : ℝ} (ht : t ∈ Icc 0 T) :
    count s t=count s 0 := by
  obtain ⟨F⟩ := exists_phaseFlowOn hT hE hB
  have h := hs.energyPrefix hT.le
  exact F.transport_integral h.f_smooth h.vlasov ht

theorem kinetic_subtracts_rest {s : Solution} {T t : ℝ} (hs : EnergyPrefix s T)
    (ht : t ∈ Icc 0 T) :
    kinetic s t = (∫ x : Vec, particleEnergy s (t,x))-count s t := by
  have hfc : Continuous (fun z : Phase => s.f (t,z)) :=
    hs.f_smooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨ht,mem_univ _⟩)
  obtain ⟨K,hK,hKs⟩ := hs.compact
  have hf : Integrable (fun z : Phase => s.f (t,z)) :=
    hfc.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport _) (hKs t ht))
  have hw := hs.weighted_phase_integrable ht
  have prod : (∫ z : Phase, q z.2 * s.f (t,z)) = ∫ x : Vec, particleEnergy s (t,x) :=
    integral_prod _ hw
  unfold kinetic count
  rw [← prod,← integral_sub hw hf]
  apply integral_congr_ae
  filter_upwards [] with z
  ring

def observedKinetic (s : Solution) (t a : ℝ) : ℝ :=
  (∫ x in cube a, field s t x)+kinetic s t

theorem same_drift {d : Datum} {s : Solution} (hs : Classical d s)
    {T a : ℝ} (hT : 0 < T) (hE : ContDiffOn ℝ 2 s.E (Icc 0 T ×ˢ (univ : Set Vec)))
    (hB : ContDiffOn ℝ 2 s.B (Icc 0 T ×ˢ (univ : Set Vec))) {t : ℝ} (ht : t ∈ Icc 0 T)
    (h0 : ∀ z : Phase, s.f (0,z) ≠ 0 → ‖z.1‖ ≤ a)
    (h1 : ∀ z : Phase, s.f (t,z) ≠ 0 → ‖z.1‖ ≤ a) :
    observedKinetic s t a-observedKinetic s 0 a=observed s t a-observed s 0 a := by
  have pref := hs.energyPrefix hT.le
  simp only [observedKinetic,kinetic_subtracts_rest pref ht,
    kinetic_subtracts_rest pref (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩),
    recorded_box_and_all_particles hs ht.1 h1,recorded_box_and_all_particles hs (t:=0) le_rfl h0]
  rw [phase_count_conserved hs hT hE hB ht]
  ring

def poly (a b c n p : ℝ) : ℝ := a*n^2+b*n*p+c*p^2

theorem cell_majorant (w e β s n p : ℝ) :
    w*((n*e)^2+(β*n*e+p*s)^2) =
      poly (w*(1+β^2)*e^2) (2*w*β*e*s) (w*s^2) n p := by
  unfold poly
  ring

theorem coefficient_upper {a b c A B C n p : ℝ}
    (ha : a≤A) (hb : b≤B) (hc : c≤C) (hn : 0≤n) (hp : 0≤p) :
    poly a b c n p ≤ poly A B C n p := by
  unfold poly
  gcongr

theorem shell_sum {ι : Type*} (S : Finset ι) (a b c : ι → ℝ) (n p : ℝ) :
    ∑ i ∈ S, poly (a i) (b i) (c i) n p =
    poly (∑ i ∈ S,a i) (∑ i ∈ S,b i) (∑ i ∈ S,c i) n p := by
  simp only [poly,Finset.sum_add_distrib,Finset.sum_mul]

theorem monitor_accept {u x y lo hi phys I O budget : ℝ} (hu : u ∈ Icc 0 1)
    (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) (hp : phys ∈ Icc (-I) O)
    (low : -budget ≤ lo-O) (high : hi+I ≤ budget) :
    |(1-u)*x+u*y-phys| ≤ budget := by
  have h := segment_drift_interval hu hx hy hp
  exact abs_le.mpr ⟨low.trans h.1,h.2.trans high⟩

end CertifiedCausalMonitor
