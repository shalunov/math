import MartinLR.Grid.Board
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 330000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

variable {C : Course M}

namespace Board
variable {D : Board C}

theorem forward (z : Before d a b j) (l : Preserves x y) (u : D.Prior d a x t) :
    D.Prior b j y t := by
  obtain ⟨i,q,h,v,g,r⟩ := u
  have e : Walk.limit x = Walk.limit y := by unfold Walk.limit;rw [l.2]
  have m : previous x = previous y := by unfold previous;rw [l.2]
  refine ⟨i,q,e.symm.trans h,ll v l.1,earlier_trans g z,fun n a => ?_⟩
  obtain ⟨k,b,c,d,u⟩ := r _ a
  exact ⟨k,b,earlier_trans c z,by rw [←m];exact d,tll u l.1⟩

theorem after (l : Preserves x y) (u : D.Final x t) : D.Final y t := by
  obtain ⟨j,h,v,g,w,z⟩ := u
  refine ⟨j,h,v,?_,?_,tll z l.1⟩
  · unfold recent transcript at g ⊢
    rw [←l.2];exact g
  · unfold previous at w ⊢
    rw [←l.2];exact w

theorem data_fields (v : D.V j = visit c x t) :
    D.depth j = dep c ∧ D.left j = addr c ∧ D.len j = request C.f c x ∧
    D.idAt j = lo x ∧ nodeAt (D.V j) = c := by
  simp only [depth,left,len,idAt,dAt,aAt,sizeAt,nodeAt,dataAt,v,visit,hi_cp,lo_cp]
  exact ⟨trivial,trivial,trivial,trivial,trivial⟩

theorem listed (v : D.V j = visit c x t) (p : D.Past j (dep c) (addr c) x)
    (g : Walk.height c = D.ht) (h : D.baseDepth+D.exp ≤ dep c) (l : addr c ≤ rank C.Z (dep c)) :
    D.Listed j := by
  obtain ⟨a,b,n,i,q⟩ := data_fields v
  rw [Listed,a,b,q,i]
  refine ⟨l,h,p.2.2.1,g,p.2.1,fun y r => ?_⟩
  obtain ⟨_,_,w,m,z⟩ := p.2.2.2 y r
  rw [n]
  unfold Earlier
  rw [show dAt (D.V j) = dep c from a,show aAt (D.V j) = addr c from b]
  exact ⟨w,llt m (length_rule C.f c x).1,z⟩

theorem nextV (D : Board C) (j) : D.V (S j) = C.P.continueAt C.f C.g (D.V j) :=
  more C.active.stepPC.1 _ _

theorem completed_leaf (q : D.V j = visit c x t) (p : D.Past j (dep c) (addr c) x)
    (l : D.Listed j) (z : addr c < rank C.Z (dep c)) :
    let y := leaf C.f C.g (cp c x)
    D.Prior (dep c) (S (addr c)) y (C.P.go (done y t)) := by
  let y := leaf C.f C.g (cp c x)
  obtain ⟨a,b,n,i,_⟩ := data_fields q
  obtain ⟨m,r,_,h,_⟩ := log_entry C.f C.g c x
  have e : Before (dep c) (addr c) (dep c) (S (addr c)) :=
    stretch_mono _ (le_of_lt (next _))
  refine ⟨S j,?_,h.trans p.1,ll p.2.1 (by rw [m];exact le_of_lt (next _)),
    earlier_trans p.2.2.1 e,fun u s => ?_⟩
  · rw [nextV,q,continueAt]
    simp only [visit,nodeAt,dataAt,trail,sizeAt,rightAt,dAt,aAt,lo_cp,hi_cp,leaf_at,Walk.close]
  rw [m,r]
  rcases ltS.mp s with rfl|t
  · exact ⟨l,by rw [a,b];exact z,by rw [a,b];exact earlier_eq _ _,.inl n,by rw [i];exact next _⟩
  obtain ⟨h',d',z',q',p'⟩ := p.2.2.2 _ t
  exact ⟨h',d',earlier_trans z' e,ll q' (le_of_lt (length_rule _ _ _).1),
    IU823FO.trans p' (next _)⟩

theorem last_leaf (u : Guarded U C.Z e C.f) (q : D.V j = visit c x t)
    (p : D.Past j (dep c) (addr c) x) (l : D.Listed j) (z : addr c = rank C.Z (dep c)) :
    let y := leaf C.f C.g (cp c x)
    D.Final y (C.P.endTree (done y t)) := by
  obtain ⟨a,b,n,i,w⟩ := data_fields q
  obtain ⟨m,r,_,_,_⟩ := log_entry C.f C.g c x
  refine ⟨j,⟨l,by rw [Terminal,a,b];exact z,fun i s => ⟨(p.2.2.2 _ s).1,(p.2.2.2 _ s).2.1⟩⟩,
    ?_,(recent_leaf _ _ _ _).trans w.symm,r.trans n.symm,by rw [m,i];exact next _⟩
  rw [q,leaf_at,Walk.terminal u z]
  simp only [endAt,visit,nodeAt,dataAt,trail,sizeAt,hi_cp,lo_cp,storeLeaf,effects,ite_true]

def flow (D : Board C) (u : Guarded U C.Z e C.f) : Flow C where
  p := D.baseDepth
  r := D.exp
  h := D.ht
  prior := D.Prior
  final := D.Final
  priorD := D.priorD
  finalD := D.finalD
  forward := forward
  after := after
  record := by
    rintro c x t g h l ⟨j,v,p⟩
    have y := listed v p g h l
    exact ⟨completed_leaf v p y,last_leaf u v p y⟩
end Board
end Schedule.Replay
end MartinLR.Grid
