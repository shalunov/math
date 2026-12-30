import B2MarkedAllRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large
variable {J : V.obj → Prop} {i j Z E G : V.obj}

theorem tallColumns.internal_tail (l : tallColumns V B γ J) : sharpEMTailTest V B J := by
  refine ⟨⟨γ,l.cap,l.bound,fun i w =>
    ⟨(l.high _ w).1,(l.high _ w).2,l.limit w⟩⟩,l.length,l.vertical,?_⟩
  intro j hj U O C E S cut i hi n nw z t p q a b am bm y
  obtain ⟨tr,_,sub,_⟩ := sharp_actual_em_history_mark l.bound (l.high _ hj).1
    (l.high _ hj).2 (sharp_actual_em_order_last cut.1.2)
  exact tupleAssignment.insert_mark cut.2 tr (l.high _ hi.1).2 (sub _ (l.high _ hj).2)
    p.1 q.1 (l.horizontal _ hj _ _ _ _ _ cut i hi.1 hi.2 n nw z t p q) a b ⟨am,bm,y⟩

def internalColumns (V : ZFCModel.{0}) : Prop :=
  ∀ B γ, V.Ordinal γ → V.sub B γ → ∃ J, sharpEMTailTest V B J

variable {κ : V.obj}
variable (h : Inaccessible V κ) (v : levels V κ H)
local notation "W₁" => rankModel h v

theorem sizeKappaGood.rank_columns (u : sizeKappaGood V κ) :
    internalColumns W₁ := by
  intro B γ o a
  obtain ⟨J,l⟩ := u.tall h v B γ o a
  exact ⟨J,l.internal_tail⟩

end IU13B2.Dyadic.InternalTree.Loom
