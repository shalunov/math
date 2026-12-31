import MartinLR.Transfer.ChunkWindow
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 410000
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

variable {K' L' R' F' G' W' P' H' T'' : Fn M}

variable (y : C.o=IU823FO.bit Y) (key : Computes C.o (IU823FO.bit C.K))

namespace Chunks

def Answer (P : N M → N M → Prop) (b : Fn M) (z r : N M) :=
  Machine.Smallest (P z) r ∨ (r=0 ∧ ¬∃ i, i<b z ∧ P z i)

theorem answerPC {P : N M → N M → Prop} (d : Check o (fun z => P (lo z) (hi z))) (u : Computes o b) :
    Check o (fun z => Answer P b (lo z) (hi z)) := by
  have p : Check o (fun z => ∀ j, j<hi z → ¬P (lo z) j) := by
    apply checkEvery _ ident.right
    exact ((d.pre (ident.left.left.pair ident.right)).congr (fun _ => by rw [lo_cp,hi_cp])).neg
  exact Test.orPC (d.both p) ((Check.eq ident.right (kon 0)).both
    ((checkSome d u).pre ident.left).neg)

theorem leastPC {P : N M → N M → Prop} (d : Check o (fun z => P (lo z) (hi z))) (u : Computes o b)
    (cap : ∀ z i, P z i → i<b z) : Computes o (fun z => minim (P z)) := by
  have p (z) : LocalPred M (P z) := fun i =>
    (d.localPred ((Num.const z).cp i)).congr fun _ => by rw [lo_cp,hi_cp]
  have ex (z) : ∃ r, Answer P b z r := by
    by_cases h : ∃ i, P z i
    · exact ⟨_,.inl (min_spec (p z) h)⟩
    exact ⟨0,.inr ⟨rfl,fun ⟨i,_,l⟩ => h ⟨i,l⟩⟩⟩
  obtain ⟨f,h,v⟩ := choose_check (P:=Answer P b) (answerPC d u) ex
  apply h.cong
  intro z
  rcases v z with r|⟨r,l⟩
  · exact (pick_iff _ _ _).mpr (.inl ⟨r,fun _ s => s.eq r⟩)
  exact (pick_iff _ _ _).mpr (.inr ⟨r,fun ⟨i,q,_⟩ => l ⟨i,cap z i q.1,q.1⟩⟩)

theorem hasPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (m : Computes C.o F') (z : Computes C.o f) (j : Computes C.o g) :
    Check C.o (fun i => Has J (K' i) (a i) (b i) (F' i) (f i) (g i)) := by
  apply (Check.lt j (J.lastPC.ap k)).both
  apply checkSome _ m
  exact (Check.eq (portionPC J (k.ap ident.left) (c.ap ident.left) (q.ap ident.left)
    (((mulPC z m).ap ident.left).add ident.right) (j.ap ident.left)) (kon 0)).neg

theorem firstPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (m : Computes C.o F') (z : Computes C.o f) :
    Computes C.o (fun i => first J (K' i) (a i) (b i) (F' i) (f i)) :=
  leastPC (P:=fun i => Has J (K' i) (a i) (b i) (F' i) (f i))
    (hasPC J (k.ap ident.left) (c.ap ident.left) (q.ap ident.left) (m.ap ident.left)
      (z.ap ident.left) ident.right) (J.lastPC.ap k) (fun _ _ h => h.1)

include y in
theorem lenPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (m : Computes C.o F') (z : Computes C.o f) :
    Computes C.o (fun i => len J O (K' i) (a i) (b i) (F' i) (f i)) :=
  Visits.lengthPC J O y k (firstPC J k c q m z)

end Chunks
end Visits
end MartinLR.Transfer
