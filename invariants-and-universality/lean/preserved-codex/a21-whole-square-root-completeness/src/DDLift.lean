import DDBlockLoss
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical


variable (T : Trees) (e : Tolerances) {n N : ℕ}

def reaches (N n : ℕ) (x : Tape Letter) (k : Row T n) :=
  ∃ j : ∀ h, Row T h, j n = k ∧ chain T e N n (x,j)

def misses (N n : ℕ) (x : Tape Letter) (k : Row T n) (p : ℤ) :=
  ¬ reaches T e N n (shiftTo x p) k

theorem reaches_up {x : Tape Letter} {k : Row T n} {j : Row T (n+1)}
    (h : reaches T e N n x k) (hc : carries T e x n j k) :
    reaches T e N (n+1) x j := by
  obtain ⟨f,hf,hl⟩ := h
  let g := Function.update f (n+1) j
  have hg : g (n+1) = j := Function.update_self _ _ _
  have he (m : ℕ) (hm : m ≤ n) : g m = f m :=
    Function.update_of_ne (by omega) _ _
  refine ⟨g,hg,?_⟩
  intro m hm hn
  change carries T e x m (g (m+1)) (g m)
  by_cases heq : m = n
  · subst m
    rwa [hg,he _ le_rfl,hf]
  rw [he _ (by omega),he _ (by omega)]
  exact hl m hm (by omega)

theorem guarded_position {a u p : ℤ} {D H q M L b : ℕ}
    (hq : 0 < q) (hu : u = a+D+b) (hb : b ≤ q) (hd : D+M*q ≤ H)
    (hp : sheltered (u-p) q M L) : a ≤ p ∧ p < a+H := by
  obtain ⟨hl,hr⟩ := hp
  have hh : (D:ℤ)+M*(q:ℤ) ≤ H := by exact_mod_cast hd
  have ht : (q:ℤ) ≤ (L+2:ℤ)*q := by nlinarith
  have ht' : (q:ℤ) < (L+2:ℤ)*q := by nlinarith
  omega

theorem position {x : Tape Letter} {a u p : ℤ} {b : ℕ} {j : Row T (n+1)}
    {m : Fin (widthAt T e n)} {c : Fin (number T e n)}
    (ht : triple x a (twisted T e (n+1) j) (widthAt T e (n+1)))
    (hu : u = cellBase T e a m c + b) (hb : b ≤ widthAt T e n)
    (hr : runAt x u (widthAt T e n) (copiesAt T e n) (cellWord T e j c))
    (hp : sheltered (u-p) (widthAt T e n) (ticksAt T e n) (guardTicks T e n))
    (i : (DualGauge.actual T e n).Time) :
    carries T e (shiftTo x p) n j (older T e n j (finProdFinEquiv (c,i))) := by
  rw [base_eq] at hu
  obtain ⟨h₁,h₂⟩ := idx_range m c
  have hh : (idx m c).toNat+1 ≤ total T e n := by unfold total; omega
  have hm := Nat.mul_le_mul_right (period T e n) hh
  rw [Nat.succ_mul,← total_shape T e n] at hm
  have hu' : u = a+↑((idx m c).toNat*period T e n)+b := by
    rw [Nat.cast_mul,Int.toNat_of_nonneg h₁]
    exact hu
  obtain ⟨hl,hg⟩ := guarded_position (DualGauge.angleAt T e n).pos hu' hb hm hp
  exact ⟨triple_center ht hl hg,c,i,⟨u-p,hp,run_shift hr⟩,rfl⟩

end ToralAbC.Nested.Descent.Shift.Paired
