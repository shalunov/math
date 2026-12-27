import PowerDefs
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith

open Set Filter Topology
noncomputable section
namespace IU234
abbrev Tape := ℕ → Bool

structure Weights where
  w : ℕ → ℝ
  pos : ∀ k, 0 < w k
  small : Tendsto w atTop (𝓝 0)
  large : Tendsto (fun n => ∑ i ∈ Finset.range n, w i) atTop atTop

def cost (w : Weights) (x y : Tape) (i : ℕ) := if x i = y i then (0 : ℝ) else w.w i
def Ew (w : Weights) (x y : Tape) := Summable (cost w x y)
def eps (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k
theorem eps_pos (k : ℕ) : 0 < eps k := pow_pos (by norm_num) _
theorem eps_sum : Summable eps := summable_geometric_of_lt_one (by norm_num) (by norm_num)
theorem eps_lim : Tendsto eps atTop (𝓝 0) := eps_sum.tendsto_atTop_zero
def zero : Tape := fun _ => false

def Ag (m : ℕ) (x y : Tape) := ∀ i < m, x i = y i
def mix (m : ℕ) (p t : Tape) : Tape := fun i => if i < m then p i else t i

universe u
structure Reading (w : Weights) where
  Y : ℕ → Type u
  met : ∀ n, MetricSpace (Y n)
  read : Tape → ∀ n, Y n
  hom : ∀ x y, Ew w x y →
    Tendsto (fun n => @dist (Y n) (met n).toDist (read x n) (read y n)) atTop (𝓝 0)
variable {w : Weights}
instance (r : Reading w) (n) : MetricSpace (r.Y n) := r.met n
def Reading.d (r : Reading w) (n : ℕ) (x y : Tape) : ℝ := dist (r.read x n) (r.read y n)
def Good (u : ℕ → Reading w) (G : Set Tape) : Prop :=
  ∀ r n, ContinuousOn (fun x => (u r).read x n) G

def Tails (m : ℕ) (a : Tape → Tape) (G : Set Tape) : Set Tape :=
  {t | ∀ x, mix m (a x) t ∈ G}

def Fit (u : ℕ → Reading w) (G U : Set Tape) (k m : ℕ) (a : Tape → Tape)
    (L N : ℕ) (t : Tape) : Prop :=
  (∀ z, Ag N z t → ∀ x, mix m (a x) z ∈ U) ∧
  (∀ z ∈ Tails m a G, Ag N z t → ∀ x r, r ≤ k → ∀ n, L ≤ n →
    (u r).d n (mix m (a x) z) (mix m (a zero) z) ≤ eps k) ∧
  (∀ z ∈ Tails m a G, Ag N z t → ∀ z' ∈ Tails m a G, Ag N z' t →
    ∀ x r, r ≤ k → ∀ n, n < L → (u r).d n (mix m (a x) z) (mix m (a x) z') ≤ eps k)
end IU234
