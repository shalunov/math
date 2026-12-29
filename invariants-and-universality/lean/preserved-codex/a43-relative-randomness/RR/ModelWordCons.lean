import RR.ModelWordTotal
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M} {r : Rays M}

local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩
local instance : Std.Associative (@times M) := ⟨fun a b c => (Grid.chain a b c).symm⟩
local instance : Std.Commutative (@times M) := ⟨times_comm⟩
variable {U W₁ : Real M → N M}

variable {b v w : N M} {I J : Γ → N M}

def consF (i w j : N M) := if j = 0 then i else look w (pred j)
def consWord (n i w : N M) := tab (S n) (consF i w)

theorem consD (n : N M) (i : Num A I) (w : Num A J) :
    Num A (fun t => consWord n (I t) (J t)) :=
  let j := Num.norm (V.last A)
  (Num.const (S n)).tab (r:=fun t => consF (I t) (J t))
    (Num.cond (j.eq (Num.const 0)) i.up (w.up.look j.pred))

theorem cons_in (i w : N M) : Inside (consF i w) :=
  let j := Num.norm (V.root M)
  graph_exists (Num.cond (j.eq (Num.const 0)) (Num.const i) ((Num.const w).look j.pred))

theorem cons_head (n i w : N M) : look (consWord n i w) 0 = i := by
  rw [consWord,look_tab (cons_in i w) (ltS.mpr (zle _)),consF,ite_eq_left rfl]

theorem cons_tail (i w : N M) (h : j < n) : look (consWord n i w) (S j) = look w j := by
  rw [consWord,look_tab (cons_in i w) (ss.mpr h),consF,ite_eq_right (sn _),pred_s]

theorem cons_box (t : i < b) (u : Box n b w) : Box (S n) b (consWord n i w) := by
  apply box_tab (cons_in i w)
  intro j l
  rcases casesN j with rfl|⟨k,rfl⟩
  · rw [consF,ite_eq_left rfl];exact t
  rw [consF,ite_eq_right (sn _),pred_s]
  exact u.2 k (ss.mp l)

theorem cons_split (u : Box (S n) b v) :
    ∃ i w, i < b ∧ Box n b w ∧ v = consWord n i w := by
  let f := fun j => look v (S j)
  have a : Inside f := graph_exists (by unfold f;fw)
  have h := u.2 0 (ltS.mpr (zle _))
  have g : Box n b (tab n f) := box_tab a (fun _ t => u.2 _ (ss.mpr t))
  refine ⟨_,_,h,g,u.eq (cons_box h g) ?_⟩
  intro j l
  rcases casesN j with rfl|⟨k,rfl⟩
  · rw [cons_head]
  rw [cons_tail _ _ (ss.mp l),look_tab a (ss.mp l)]

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
