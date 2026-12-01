import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace PlasmaBench.Flux

/-- Numerators of a directed interval in joules with a common positive denominator. -/
structure Band where
  low : ℤ
  high : ℤ
  deriving DecidableEq

def zero : Band := ⟨0, 0⟩

def add (a b : Band) : Band := ⟨a.low + b.low, a.high + b.high⟩

def contains (den : ℤ) (band : Band) (value : ℝ) : Prop :=
  (band.low : ℝ) ≤ (den : ℝ) * value ∧ (den : ℝ) * value ≤ (band.high : ℝ)

theorem zero_contains (den : ℤ) : contains den zero 0 := by
  simp [contains, zero]

theorem add_contains {den : ℤ} {a b : Band} {x y : ℝ}
    (hx : contains den a x) (hy : contains den b y) : contains den (add a b) (x + y) := by
  unfold contains add
  simp only [Int.cast_add, mul_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

def sumBands : List Band → Band
  | [] => zero
  | x :: xs => add x (sumBands xs)

def sumValues : List ℝ → ℝ
  | [] => 0
  | x :: xs => x + sumValues xs

theorem sum_contains {den : ℤ} {bins : List Band} {values : List ℝ}
    (h : List.Forall₂ (contains den) bins values) : contains den (sumBands bins) (sumValues values) := by
  induction h with
  | nil => exact zero_contains den
  | cons h _ ih => exact add_contains h ih

def bandKnots : List (List Band) → Band → List Band
  | [], a => [a]
  | bins :: rest, a => a :: bandKnots rest (add a (sumBands bins))

def valueKnots : List (List ℝ) → ℝ → List ℝ
  | [], x => [x]
  | vals :: rest, x => x :: valueKnots rest (x + sumValues vals)

/-- If each primitive contains the physical contribution of its time bin, every
    cumulative reporting knot contains the sum of those physical contributions. -/
theorem cumulative_contains {den : ℤ} {bins : List (List Band)} {values : List (List ℝ)}
    (h : List.Forall₂ (List.Forall₂ (contains den)) bins values) {initial : Band} {x : ℝ}
    (start : contains den initial x) :
    List.Forall₂ (contains den) (bandKnots bins initial) (valueKnots values x) := by
  induction h generalizing initial x with
  | nil => exact .cons start .nil
  | cons h _ ih => exact .cons start (ih (add_contains start (sum_contains h)))

#print axioms cumulative_contains

end PlasmaBench.Flux
