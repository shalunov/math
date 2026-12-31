import Edge.Rigid.Marginal
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge.Rigid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w q r x y z : N M} {a b c f o : Fn M}
variable {p p' : Γ → N M}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
open Directed.Product Directed.Product.Letter Directed.Product.PrimeRow
set_option maxHeartbeats 75000
set_option maxRecDepth 3000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid FirstJump.Internal.Estimates
open FirstJump.Transfer.Internal (plus_eq)
variable {op D₀ : N M → N M → N M}
variable {F G H J : N M → N M → N M}
open Directed.Tensor
variable {T : N M → N M → N M} {u v : Fn M} {B R Z : Real M}
variable {P Q : N M}
variable {U V W : Γ → M.obj} {I₁ I₂ I₃ I₄ I₅ I₆ : Γ → N M}

def hit (x y : N M) : N M := if x = y then 1 else 0

def miss (x y : N M) : N M := if x = y then 0 else 1

theorem split_hit (x y : N M) : hit x y + miss x y = 1 := by
  unfold hit miss;split <;> grind only

theorem missD (x : Num A p) (y : Num A p') : Num A (fun z => miss (p z) (p' z)) :=
  Num.cond (x.eq y) (Num.const _) (Num.const _)

theorem hitD (x : Num A p) (y : Num A p') : Num A (fun z => hit (p z) (p' z)) :=
  Num.cond (x.eq y) (Num.const _) (Num.const _)

def tabulate (f : Fn M) (x : N M) := hit (f x)

theorem tab_matrix (a : Inside f) : Matrix (tabulate f) :=
  fun x y => hitD ((FnV.fixed a).call x) y

theorem hit_in (x : N M) : Inside (hit x) :=
  graph_exists (hitD (Num.const _) (Num.norm (V.root M)))

theorem hit_sq (x y : N M) : hit x y * hit x y = hit x y := by
  unfold hit
  split <;> grind only

theorem hit_sum (l : x < q) : sigma q (hit x) = 1 := singleton_sum _ _ _ l

theorem raw_hit (a : Inside f) (b : ∀ i, i < n → f i < q) :
    raw n q (tabulate f) = n := by
  apply Eq.trans (sigma_eq (raw_in (tab_matrix a) q) (inside_const 1) _)
  · exact (sum_const _ _).trans (times_one _)
  intro i p
  unfold mass2 tabulate
  simp only [hit_sq]
  exact hit_sum (b _ p)

theorem dirac_gap (l : x < q) (b : y < q) (p : z < q) :
    offsetGap q z (hit x) (hit y) ≤ 2*miss (cyc q z x) y := by
  have r := hit_in x
  have s : Inside (rotateAt q z (hit y)) :=
    graph_exists (hitD (Num.const y) (cycD q (Num.const z) (Num.norm (V.root M))))
  by_cases e : cyc q z x = y
  · have t : ∀ i, i < q → hit x i = rotateAt q z (hit y) i := by
      intro i d
      have v : y = cyc q z i ↔ x = i := ⟨fun w => cyc_cancel p l d (e.trans w),by rintro rfl;exact e.symm⟩
      simp only [hit,rotateAt,v]
    have a := squareGap_in r s
    have o : offsetGap q z (hit x) (hit y) = 0 := by
      refine Eq.trans (sigma_eq (n:=q) a (inside_const 0) ?_) ?_
      · intro i w
        rw [t i w]
        have h := squareGap_eq (rotateAt q z (hit y) i) (rotateAt q z (hit y) i)
        grind only
      rw [sum_const]
      grind only
    rw [o];exact zle _
  rw [miss,ite_eq_right e]
  have w := squareSum_eq r s q
  have X : sigma q (fun i => hit x i * hit x i) = 1 := by
    simp only [hit_sq];exact hit_sum l
  have Y : sigma q (fun i => rotateAt q z (hit y) i * rotateAt q z (hit y) i) = 1 := by
    simp only [rotateAt,hit_sq]
    exact (by_op (cyc_latin q) (cycD q) (hit_in y) p).trans (hit_sum b)
  rw [X,Y] at w
  exact ll (leQ _ _) (.inl (w.trans (by grind only)))

end Edge.Rigid
