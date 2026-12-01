import Mathlib.Tactic

/- Exact-arithmetic Yee difference identities on the unbounded Cartesian lattice.
   Spatial and temporal units are combined in the single Courant factor λ. -/
namespace PlasmaBench.Yee

abbrev Scalar := ℤ → ℤ → ℤ → ℝ

structure Field where
  x : Scalar
  y : Scalar
  z : Scalar

def mx (f : Scalar) : Scalar := fun i j k => f i j k - f (i - 1) j k
def my (f : Scalar) : Scalar := fun i j k => f i j k - f i (j - 1) k
def mz (f : Scalar) : Scalar := fun i j k => f i j k - f i j (k - 1)
def px (f : Scalar) : Scalar := fun i j k => f (i + 1) j k - f i j k
def py (f : Scalar) : Scalar := fun i j k => f i (j + 1) k - f i j k
def pz (f : Scalar) : Scalar := fun i j k => f i j (k + 1) - f i j k

def curlM (a : Field) : Field :=
  ⟨my a.z - mz a.y, mz a.x - mx a.z, mx a.y - my a.x⟩

def curlP (a : Field) : Field :=
  ⟨py a.z - pz a.y, pz a.x - px a.z, px a.y - py a.x⟩

def divM (a : Field) : Scalar := mx a.x + my a.y + mz a.z
def lap (f : Scalar) : Scalar := px (mx f) + py (my f) + pz (mz f)

def addScaled (a : Field) (r : ℝ) (b : Field) : Field :=
  ⟨a.x + r • b.x, a.y + r • b.y, a.z + r • b.z⟩

theorem div_curl (a : Field) : divM (curlM a) = 0 := by
  funext i j k
  simp [divM, curlM, mx, my, mz]
  ring

theorem curl_curl_z (a : Field) :
    (curlM (curlP a)).z = pz (divM a) - lap a.z := by
  funext i j k
  simp [curlM, curlP, divM, lap, mx, my, mz, px, py, pz]
  ring

theorem div_linear (a b : Field) (r : ℝ) :
    divM (addScaled a r b) = divM a + r • divM b := by
  funext i j k
  simp [divM, addScaled, mx, my, mz, smul_eq_mul]
  ring

theorem curl_z_linear (a b : Field) (r : ℝ) :
    (curlM (addScaled a r b)).z = (curlM a).z + r • (curlM b).z := by
  funext i j k
  simp [curlM, addScaled, mx, my, smul_eq_mul]
  ring

structure State where
  electric : Field
  magnetic : Field

def step (r : ℝ) (s : State) : State :=
  let e := addScaled s.electric r (curlP s.magnetic)
  ⟨e, addScaled s.magnetic (-r) (curlM e)⟩

def Compatible (s : State) : Prop :=
  divM s.magnetic = 0 ∧ s.magnetic.z = 0 ∧ (curlM s.electric).z = 0

theorem compatible_step (r : ℝ) (s : State) (hs : Compatible s) :
    Compatible (step r s) := by
  obtain ⟨hd, hb, he⟩ := hs
  have cc : (curlM (curlP s.magnetic)).z = 0 := by
    rw [curl_curl_z, hd, hb]
    funext i j k
    simp [lap, mx, my, mz, px, py, pz]
  have en : (curlM (addScaled s.electric r (curlP s.magnetic))).z = 0 := by
    rw [curl_z_linear, he, cc]
    simp
  refine ⟨?_, ?_, en⟩
  · change divM (addScaled s.magnetic (-r) _) = 0
    rw [div_linear, hd, div_curl]
    simp
  · change s.magnetic.z + (-r) • (curlM (addScaled s.electric r (curlP s.magnetic))).z = 0
    rw [hb, en]
    simp

def advance (r : ℝ) (s : State) : ℕ → State
  | 0 => s
  | n + 1 => step r (advance r s n)

theorem compatible_all_steps (r : ℝ) (s : State) (hs : Compatible s) (n : ℕ) :
    Compatible (advance r s n) := by
  induction n with
  | zero => exact hs
  | succ n ih => exact compatible_step r _ ih

theorem zero_axial_all_steps (r : ℝ) (s : State) (hs : Compatible s) (n : ℕ) :
    (advance r s n).magnetic.z = 0 := (compatible_all_steps r s hs n).2.1

def axialPotential (a : Scalar) : State :=
  ⟨⟨0, 0, 0⟩, curlM ⟨0, 0, a⟩⟩

theorem axialPotential_compatible (a : Scalar) : Compatible (axialPotential a) := by
  refine ⟨div_curl _, ?_, ?_⟩ <;> funext i j k <;> simp [axialPotential, curlM, mx, my]

end PlasmaBench.Yee

#print axioms PlasmaBench.Yee.div_curl
#print axioms PlasmaBench.Yee.curl_curl_z
#print axioms PlasmaBench.Yee.compatible_step
#print axioms PlasmaBench.Yee.zero_axial_all_steps
#print axioms PlasmaBench.Yee.axialPotential_compatible
