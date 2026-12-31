import MartinLR.Grid.Sums
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

def Wins (q n : N M) (g : Fn M) := ∀ j, j < n → q < g j

theorem winsD {Q J : Γ → N M} {G : Γ → Fn M}
    (x : Num A Q) (y : Num A J) (g : FnV A G) :
    D A (fun a => Wins (Q a) (J a) (G a)) :=
  D.allN (r:=fun a j => j < J a → Q a < G a j)
    (((Num.norm (V.last _)).lt y.up).imp (x.up.lt g))

def bit (p : Prop) : N M := if p then 1 else 0

theorem bitD {p : Γ → Prop} (u : D A p) : Num A (fun a => bit (p a)) :=
  Num.cond u (Num.const _) (Num.const _)

theorem bit_eq {p : Prop} (u : p) : bit (M:=M) p = 1 := ite_eq_left u
theorem bit_ne {p : Prop} (u : ¬p) : bit (M:=M) p = 0 := ite_eq_right u

theorem sq_step (x y q : N M) (h : y ≤ q) :
    2*x*y + x*q ≤ x*x + y*y + 2*q*q := by
  rcases total x q with k|k
  · exact add_bound (young x y) (ll (mul_rle k q) (slack (q*q) (by grind)))
  have w := mul_rle (le_of_lt k) q
  have f := mul_rle h q
  have a := young x (y+q)
  rw [show 2*x*(y+q) = 2*x*y + x*q + x*q by grind,
    show x*x + (y+q)*(y+q) = x*x + y*y + y*q + y*q + q*q by grind] at a
  rw [show 2*q*q = q*q + q*q by grind]
  grind only

theorem gain (u : Inside g) (e : sigma n g = n*x)
    (j : N M) (k : j < n) (h : g j ≤ q) :
    n*(x*x) + x*q ≤ sigma n (fun i => g i*g i) + 2*q*q := by
  let c := fun i => if j = i then x*q else 0
  let d := fun i => if j = i then 2*q*q else 0
  have step (i : N M) (_ : i < n) : 2*x*g i + c i ≤ x*x + g i*g i + d i := by
    by_cases hi : j = i
    · subst i
      simpa only [c,d,ite_eq_left rfl] using sq_step x (g j) q h
    · simp only [c,d, ite_eq_right hi]
      exact add_bound (young x _) (refl _)
  have ic : Inside c :=
    graph_exists (Num.cond ((Num.const j).eq (Num.norm (V.root M))) (Num.const _) (Num.const _))
  have id' : Inside d :=
    graph_exists (Num.cond ((Num.const j).eq (Num.norm (V.root M))) (Num.const _) (Num.const _))
  have z := sigma_mono (fnPlus (fnProd (inside_const (2*x)) u) ic)
    (fnPlus (fnPlus (inside_const (x*x)) (fnProd u u)) id') step
  rw [sum_add (fnProd (inside_const _) u) ic,sum_add (fnPlus (inside_const _) (fnProd u u)) id',sum_lmul _ u,
    sum_add (inside_const _) (fnProd u u),sum_const,e,show sigma n c = x*q from singleton_sum _ _ _ k,
    show sigma n d = 2*q*q from singleton_sum _ _ _ k] at z
  rw [show 2*x*(n*x) = n*(x*x)+n*(x*x) by grind] at z
  grind only

theorem node (u : Inside g) (e : sigma n g = n*x) (b : x ≤ t*q) :
    n*(x*x) + q*x ≤ sigma n (fun i => g i*g i) + 2*q*q + (t*q*q)*bit (Wins q n g) := by
  by_cases h : Wins q n g
  · have l := sigma_mono (fnProd (inside_const (2*x)) u)
      (fnPlus (inside_const (x*x)) (fnProd u u)) (n:=n) (fun i _ => young x (g i))
    rw [sum_lmul _ u,sum_add (inside_const _) (fnProd u u),e,sum_const,
      show 2*x*(n*x) = n*(x*x)+n*(x*x) by grind] at l
    have w := mul_rle b q
    rw [bit_eq h,show t*q*q*1 = t*q*q from times_one _,show q*x = x*q from times_comm _ _]
    have := zle (2*q*q)
    grind only
  · have j : ∃ i, i < n ∧ g i ≤ q := by
      apply Classical.byContradiction
      intro bad
      exact h (fun i hi => (total (g i) q).resolve_left fun v => bad ⟨i,hi,v⟩)
    obtain ⟨i,hi,ki⟩ := j
    rw [show q*x = x*q from times_comm _ _]
    exact ll (gain u e i hi ki) (leP _ _)

end MartinLR.Grid
