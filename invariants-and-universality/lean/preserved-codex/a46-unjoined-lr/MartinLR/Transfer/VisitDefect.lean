import MartinLR.Transfer.VisitMenu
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

def report (i : N M) :=
  let c := lo (hi (config J i))
  let x := lo (hi (hi (config J i)))
  menu J O (lo (point J i)) c (hi (pred (C.δ (Walk.key c x))))

theorem reportPC (y : C.o=IU823FO.bit Y) : Computes C.o (report J O) :=
  let v := configPC J
  menuPC J O y (pointPC J).left v.right.left
    (C.run.disp.ap (keyPC v.right.left v.right.right.left)).prev.right

def Fails (D T : Real M) (k c : N M) :=
  price J O k c < pow (Walk.exponent c)*Schedule.score (coins J O k)
    (Cut.mask C.K (cutOf c)) (valAt J O k c D) T

def Problem (D T : Real M) (i : N M) :=
  ∃ k j c x t, entry J k j=visit c x t ∧ lo x=i ∧
    C.δ (Walk.key c x)≠0 ∧ lo (pred (C.δ (Walk.key c x)))=0 ∧
    Fails J O D T k c ∧ ¬Fails J O D T k (Walk.child c i (C.δ (Walk.key c x)))

theorem childRate (c i x : N M) :
    Walk.exponent (Walk.child c i x)=Walk.exponent c+Codes.rate i (S (hi (pred x))) := by
  simp only [Walk.child,Walk.exponent,Walk.node,lo_cp,hi_cp]
  let j := S (hi (pred x))
  change lo (hi c)+4*i+4*j = lo (hi c)+((i+i)+(i+i)+((j+j)+(j+j)))
  grind

theorem valChild (k c i x : N M) (D : Real M) :
    valAt J O k (Walk.child c i x) D=valAt J O k c D := by
  have h : share J k (Walk.child c i x) = share J k c := by
    funext l
    simp only [share,Within,Walk.child,Walk.node,dep,Walk.addr,lo_cp,hi_cp]
    split <;> rename_i h <;> simp [h]
  unfold valAt
  rw [h]

theorem priceChild (k c i x : N M) :
    price J O k (Walk.child c i x)=price J O k c := by
  simp only [price,size,Walk.child,Walk.node,dep,lo_cp,hi_cp]

theorem asVisit (h : entry J k j=visit c x t) : Visit J (lo x) k j := by
  change lo (entry J k j)=1 ∧ counter (entry J k j)=lo x
  rw [h,visit_count,visit,lo_cp]
  exact ⟨rfl,rfl⟩

theorem problem_defect (y : C.o=IU823FO.bit Y) (p : Problem J O D T i) :
    Reports.Defect (Hierarchy.order C.order) (report J O) D T i := by
  obtain ⟨k,j,c,x,t,a,rfl,b,d,f,g⟩ := p
  have v := asVisit J a
  let r := C.δ (Walk.key c x)
  have l : Cut.Last C.K (cutOf c) (hi (pred r)) := by
    rcases C.impl.dispatch.get c x with ⟨_,h⟩|⟨q,l,h⟩|⟨_,ρ,ξ,_,_,_,h⟩
    · exact (b h).elim
    · unfold r
      rwa [h,pred_s,hi_cp]
    rw [h,pred_s,lo_cp] at d
    exact (sn _ d).elim
  refine ⟨hi (pred r),?_⟩
  simp only [report,config_at J v,selected_at J v,a,visit,lo_cp,hi_cp]
  rw [read J O y]
  apply Codes.scheduler_defect C.order l (valMeasured J O k c D) (valWindow J O k c D) f
  unfold Fails at g
  rw [priceChild,childRate,valChild,show cutOf (Walk.child c (lo x) r)=S (hi (pred r))
    by rw [Walk.child,cutOf,Walk.node,lo_cp]] at g
  exact (total _ _).resolve_right g

end Visits
end MartinLR.Transfer
