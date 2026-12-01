import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PlasmaBench.Pulse

/-- Lower endpoints of the outward, terminal self and mixed transfers in microjoules. -/
noncomputable def selfFloor : ℝ := 7123582225812964137546875 / 2417851639229258349412352
noncomputable def mixedFloor : ℝ := 48935613665515549832296875 / 1208925819614629174706176

/-- A model that evolves only the free pulse omits a positive terminal transfer
    uniformly on the charged family. The physical quadrature supplies the two endpoint hypotheses. -/
theorem terminal_omission {n b s x p : ℝ}
    (hn : 1 / 2 ≤ n) (hb : 1 / 2 ≤ b) (hs : selfFloor ≤ s) (hx : mixedFloor ≤ x) :
    1085 / 100 < |(n ^ 2 * s + n * b * x + b ^ 2 * p) - b ^ 2 * p| := by
  have hn0 : 0 ≤ n := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hnn : (1 / 2 : ℝ) * (1 / 2) ≤ n * n :=
    mul_le_mul hn hn (by norm_num) hn0
  have hnb : (1 / 2 : ℝ) * (1 / 2) ≤ n * b :=
    mul_le_mul hn hb (by norm_num) hn0
  have hself : (1 / 2 : ℝ) * (1 / 2) * selfFloor ≤ n * n * s :=
    mul_le_mul hnn hs (by norm_num [selfFloor]) (mul_nonneg hn0 hn0)
  have hmixed : (1 / 2 : ℝ) * (1 / 2) * mixedFloor ≤ n * b * x :=
    mul_le_mul hnb hx (by norm_num [mixedFloor]) (mul_nonneg hn0 hb0)
  calc
    (1085 : ℝ) / 100 < 1 / 2 * (1 / 2) * selfFloor + 1 / 2 * (1 / 2) * mixedFloor := by
      norm_num [selfFloor, mixedFloor]
    _ ≤ n * n * s + n * b * x := add_le_add hself hmixed
    _ = (n ^ 2 * s + n * b * x + b ^ 2 * p) - b ^ 2 * p := by ring
    _ ≤ _ := le_abs_self _

#print axioms terminal_omission

end PlasmaBench.Pulse
