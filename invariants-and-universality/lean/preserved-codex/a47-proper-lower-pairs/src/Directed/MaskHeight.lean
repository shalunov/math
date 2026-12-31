import Directed.FamilyLabels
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


namespace MaskRead
open RR.Internal.Consumer RR.Internal.Listing.Path
variable {D : Real M → Prop} {F : Real M → Real M}
variable {L : Engine M} {r : Op M}
set_option maxHeartbeats 1800000

/-- The west action of A.4.3 acts by prepending an edge, except
possibly at the most recent edge. Height indexes the mask bit. -/
def nextHeight (i t : N M) :=
  if i = 0 then (0 : N M) else S (look t (hi (pred i)))

def extend (i t : N M) := put t (tab (S i) (fun _ => nextHeight i t))
def heights (n : N M) := iter 0 extend n
def height (i : N M) := nextHeight i (heights i)

theorem extendD (a : Num A p) (b : Num A q) :
    Num A (fun w => extend (p w) (q w)) := by
  apply b.put
  apply a.s.tab
  exact Num.cond (a.up.eq (Num.const 0)) (Num.const 0) (b.up.look a.up.pred.hi).s

theorem extend_step : Step (extend (M:=M)) := fun i t => extendD i t

theorem heightsD (a : Num A p) : Num A (fun w => heights (p w)) := by
  apply Num.iter (s:=fun _ => extend) (Num.const 0) a
  apply extendD <;> fw

theorem nextPC (u : Computes o a) (v : Computes o b) :
    Computes o (fun i => nextHeight (a i) (b i)) :=
  u.ifz (kon 0) (v.look u.prev.right).succ

theorem heightsPC (u : Computes o a) : Computes o (fun i => heights (a i)) := by
  apply loop (s:=fun _ => extend) u (kon 0)
  apply ident.right.right.put
  apply Computes.tab (r:=fun i _ => nextHeight (lo (hi i)) (hi (hi i))) ident.right.left.succ
  exact nextPC ident.left.right.left ident.left.right.right

theorem heightPC (u : Computes o a) : Computes o (fun i => height (a i)) :=
  nextPC u (heightsPC u)

theorem heightD (a : Num A p) : Num A (fun w => height (p w)) :=
  (FnV.fixed (heightPC (ident (o:=Null M))).1).call a

theorem heights_s (n : N M) : heights (S n) = extend n (heights n) :=
  iter_succ _ extend_step _

theorem heights_len (n : N M) : lo (heights n) = n := by
  apply D.ind (r:=fun n => lo (heights n) = n) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (heightsD i).lo.eq i
  · rw [heights,iter_zero _ extend_step,lo_zero]
  intro j h
  rw [heights_s,extend,size_put,stop,lo_tab,h,ite_eq_left (next _)]

theorem height_at (a : i < n) : look (heights n) i = height i := by
  apply D.ind (r:=fun n => i < n → look (heights n) i = height i) _
    (fun e => (lt0 _ e).elim) _ n a
  · let j := Num.norm (V.root M)
    exact ((Num.const i).lt j).imp
      (((heightsD j).look (Num.const i)).eq (Num.const _))
  intro j h e
  have t : i < lo (heights (S j)) := by rwa [heights_len]
  rw [heights_s,extend] at t ⊢
  rw [look_put t,heights_len]
  rcases ltS.mp e with rfl|u
  · rw [ite_eq_right (fun h => ne_of_lt h rfl),look_tab (inside_const _) e];rfl
  rw [ite_eq_left u,h u]

theorem height_node (s i : N M) : height (Shift.node s i) = S (height i) := by
  unfold height nextHeight
  rw [ite_eq_right (show Shift.node s i ≠ 0 from sn _),show hi (pred (Shift.node s i)) = i from tail_node s i,
    height_at (grows s i)]
  rfl

end MaskRead

end Directed
