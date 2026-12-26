import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum
namespace ExactD3
def c1 : ℚ := -97723271 / 100000000
def c2 : ℚ := 11381687 / 10000000
def c3 : ℚ := 8432987 / 6250000
def slope : ℚ := -(c1 + c2 / 2 + c3 / 3)
def intercept (n : ℕ) : ℚ := 1 - c2 * ((n % 2 : ℕ) : ℚ) / 2 - c3 * ((n % 3 : ℕ) : ℚ) / 3
def chord (n j p : ℕ) : ℚ :=
  let h : ℚ := 1 / p
  let l : ℚ := n + j * h
  let r := l + h
  let a := intercept n + slope * j * h
  let d := slope * h
  h * ((a^2 / 2 + a*d/3+d^2/12) / l^2 + (a^2/2+2*a*d/3+d^2/4)/r^2)
def scale : ℚ := 10000000000000000
def units (r : ℚ) : ℤ := - (-(scale*r).num / (scale*r).den)
def subdivisions (n : ℕ) : ℕ := if n < 16 then 32 else 1
def cellUnits (n : ℕ) : ℤ := ((List.range (subdivisions n)).map
  (fun j => units (chord n j (subdivisions n)))).sum
def prefixUnits : ℤ := units (slope^2) + ((List.range 599).map (fun i => cellUnits (i+1))).sum
def periodSquare : ℚ := ((List.range 6).map (fun n => (intercept n)^2 +
  intercept n * slope + slope^2/3)).sum
def directUpper : ℚ := (prefixUnits : ℚ)/scale + periodSquare / (36 * 99)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem prefixUnits_exact : prefixUnits = 933907306523933 := by decide +kernel
theorem periodSquare_exact : periodSquare = 9933723529397921/6000000000000000 := by decide +kernel
theorem directUpper_exact : directUpper = 912273230818261931/9720000000000000000 := by
  unfold directUpper
  rw [prefixUnits_exact, periodSquare_exact]
  norm_num [scale]
theorem directUpper_lt : directUpper < 939/10000 := by rw [directUpper_exact]; norm_num
theorem rounding_valid (r : ℚ) : r ≤ (units r : ℚ) / scale := by
  apply (le_div_iff₀ (by norm_num [scale] : 0 < scale)).2
  rw [mul_comm]
  rw [units, ← Rat.ceil_def']
  exact Int.le_ceil _
#print axioms prefixUnits_exact
#print axioms periodSquare_exact
#print axioms directUpper_lt
#print axioms rounding_valid
end ExactD3
