import B2RankMarkedTails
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
variable {κ δ i j n m J E G d e w z : V.obj}

def highIncreasing (V : ZFCModel.{0}) (n f : V.obj) :=
  ∀ i j x y, V.mem i n → V.mem j n → V.mem i j →
    V.atPair f i x → V.atPair f j y → V.mem x y

theorem highIncreasing.form (n f : Nat) :
    sharpEMUniform (fun V s => highIncreasing V (s n) (s f)) := by
  unfold highIncreasing
  repeat first
    | apply sharpEMUniform.atPair
    | apply sharpEMUniform.atom
    | apply sharpEMUniform.imp
    | apply sharpEMUniform.every

theorem highIncreasing.read (h : V.Map f n J) :
    highIncreasing V n f ↔ ∀ i j, V.mem i n → V.mem j n → V.mem i j →
      V.mem (V.app f i) (V.app f j) := by
  constructor
  · exact fun z i j a b c => z _ _ _ _ a b c (h.2 _ a).2 (h.2 _ b).2
  intro z i j x y a b c u w
  rw [← map_at h u,← map_at h w]
  exact z _ _ a b c

def highTuple (V : ZFCModel.{0}) (J i n f : V.obj) :=
  V.Map f n J ∧ (∀ k x, V.mem k n → V.atPair f k x → ¬V.mem x i) ∧
    highIncreasing V n f

theorem highTuple.form (J i n f : Nat) :
    sharpEMUniform (fun V s => highTuple V (s J) (s i) (s n) (s f)) := by
  unfold highTuple
  repeat first
    | apply highIncreasing.form
    | apply sharpEMUniform.graph
    | apply sharpEMUniform.atPair
    | apply sharpEMUniform.atom
    | apply sharpEMUniform.both
    | apply sharpEMUniform.neg
    | apply sharpEMUniform.imp
    | apply sharpEMUniform.every

theorem highTuple.read : highTuple V J i n f ↔ markedTuple V J i n f := by
  apply and_congr_right
  intro a
  refine and_congr ?_ (highIncreasing.read a)
  exact ⟨fun u _ h => u _ _ h (a.2 _ h).2,fun r _ x h p => by rw [← map_at a p]; exact r _ h⟩

end IU13B2.Dyadic.InternalTree.Loom
