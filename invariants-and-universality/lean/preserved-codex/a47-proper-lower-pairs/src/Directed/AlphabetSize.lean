import Directed.Remainders
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

namespace Letter
open PrimeRow
variable {u₀ p₀ q₀ h₀ a₀ b₀ c₀ d₀ : N M}

/-- Cardinality of the alternating group, recursively from two letters. -/
def order (n : N M) := iter 1 (fun i y => times (S (S (S i))) y)
  (IU823FO.pred (IU823FO.pred n))

theorem orderPC (h : Computes o a) : Computes o (fun i => order (a i)) :=
  loop (s:=fun _ j y => times (S (S (S j))) y) h.prev.prev (kon 1)
    (factorPC ident.right.left.succ.succ.succ ident.right.right)

theorem orderD (h : Num A p) : Num A (fun z => order (p z)) :=
  (FnV.fixed (orderPC (o:=Null M) ident).1).call h

theorem order_step (v : 1 < n) : order (S n) = times (S n) (order n) := by
  rcases casesN n with rfl|⟨i,rfl⟩
  · exact (lt0 _ v).elim
  rcases casesN i with rfl|⟨j,rfl⟩
  · exact (ir _ v).elim
  unfold order
  simp only [pred_s]
  exact iter_succ _ (s:=fun k y => times (S (S (S k))) y)
    (fun a b => timesD a.s.s.s b) _

theorem order_two (M : Model.{u}) : order (S (1 : N M)) = 1 := by
  change order (S (S (0 : N M))) = 1
  unfold order
  simp only [pred_s]
  exact iter_zero _ (s:=fun k y => times (S (S (S k))) y)
    (fun a b => timesD a.s.s.s b)

theorem order_pos (v : 1 < n) : 0 < order n := by
  obtain ⟨j,rfl⟩ := apart (Sle.mpr v)
  apply D.ind (r:=fun k => 0 < order (plus (S 1) k)) _ _ _ j
  · exact (Num.const _).lt (orderD ((Num.const _).add (Num.norm (V.root M))))
  · rw [p0,order_two];exact next _
  intro i h
  rw [ps,order_step (Sle.mp (leP _ i))]
  exact tll (ltS.mpr (zle _)) (grow h _)

theorem order_eq (v : 1 < n) : ev (order n) = fact n := by
  obtain ⟨j,rfl⟩ := apart (Sle.mpr v)
  apply D.ind (r:=fun k => ev (order (plus (S 1) k)) = fact (plus (S 1) k)) _ _ _ j
  · let t := (Num.const (S 1)).add (Num.norm (V.root M))
    exact ((orderD t).add (orderD t)).eq (factD t)
  · rw [p0,order_two,fact_step]
    have p : fact (1 : N M) = 1 := by
      change fact (S (0 : N M)) = 1
      rw [fact_step]
      change times (fact (0 : N M)) 1 = 1
      rw [times_one]
      exact iter_zero _ (s:=fun k y => times y (S k)) (fun a b => timesD b a.s)
    rw [p,times_comm,times_one,ev,plus_one]
  intro i h
  rw [ps,order_step (Sle.mp (leP _ i)),fact_step,←h,times_comm (ev _)]
  unfold ev
  rw [times_add]

def five (M : Model.{u}) := S (S (S (S (1 : N M))))

theorem five_gt (M : Model.{u}) : 1 < five M := ss.mpr (ltS.mpr (zle _))

theorem five_even (M : Model.{u}) : ∃ y, order (five M) = ev y := by
  let t : N M := S (S 1)
  have h : 1 < t := ss.mpr (ltS.mpr (zle _))
  have a : S t = plus (S 1) (S 1) := by rw [ps,plus_one]
  change ∃ y, order (S (S t)) = ev y
  rw [order_step (tll h (.inr (next _))),order_step h,times_comm (S t),a,times_add,times_add]
  exact ⟨_,rfl⟩

end Letter

end Product

end Directed
