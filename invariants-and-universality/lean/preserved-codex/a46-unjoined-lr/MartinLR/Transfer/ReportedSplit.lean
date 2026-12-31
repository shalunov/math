import MartinLR.Transfer.AtGrid

/-! Pointwise handoff at the fields of MartinLR.Replay.Reported.
The witnessing stream stays existential throughout. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

variable {F : Real M → M.obj} {A' : Real M}

def Repeated (F : Real M → M.obj) {K : Real M} (h : Full K) (z : Real M) :=
  ∃ a t A D g, F z=degree A ∧ Marks.RandomMark z (Hierarchy.joined K) (join a t) ∧
    TLe D A ∧ Computes (IU823FO.bit (join z a)) g ∧
    ∀ n, ∃ i, n<i ∧ Reports.Defect (Hierarchy.order h) g D t i

def Residual (F : Real M → M.obj) (K z : Real M) :=
  ∃ w X A a T D, z=join w X ∧ F z=degree A ∧
    Marks.RandomMark z (Hierarchy.joined K) (join a T) ∧
    degree (join z a)=degree (jump z) ∧ MartinLof (join z a) D ∧ TLe D A ∧
    ∃ e, ∃ H : Catalogue w, ∃ C : Course M, ∃ J : Journal C (join w X) e,
      ∃ y : C.o=IU823FO.bit (join (join w X) a), C.K=K ∧
      Late J (J.observer H (join_l _ _) (join_r _ _) y) D T

theorem reported_split (h : Full K) (v : F (join w X)=degree A')
    (m : Marks.RandomMark (join w X) (Hierarchy.joined K) (join A₀ T))
    (r : degree (join (join w X) A₀)=degree (jump (join w X)))
    (d : MartinLof (join (join w X) A₀) D) (a : TLe D A')
    (H : Catalogue w) (J : Journal C (join w X) e)
    (y : C.o=IU823FO.bit (join (join w X) A₀)) (k : C.K=K)
    (s : J.Scheduled K D T (J.observer H (join_l _ _) (join_r _ _) y)) :
    Repeated F h (join w X) ∨ Residual F K (join w X) := by
  subst K
  let O := J.observer H (join_l _ _) (join_r _ _) y
  rcases alternatives J O y s with ⟨_,_,g⟩|b
  · have p := reportPC J O y
    rw [y] at p
    exact .inl ⟨A₀,T,A',D,report J O,v,m,a,p,g⟩
  exact .inr ⟨w,X,A',A₀,T,D,rfl,v,m,r,d,a,e,H,C,J,y,rfl,b⟩

end Visits
end MartinLR.Transfer
