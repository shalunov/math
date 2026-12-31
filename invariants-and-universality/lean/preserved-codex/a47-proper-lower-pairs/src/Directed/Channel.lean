import Directed.ActualMeet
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

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

variable {h₀ p₀ a₀ b₀ c₀ : N M}

open LeastPredecessor.Internal

open _root_.Edge FirstJump.Minima.Internal

open Design
variable {O : Real M}

/-- Remaining arithmetic and program data, at the level of single
letters and fixed program indices. -/
structure Implementation (g : Arithmetic M) (d : Design M) : Prop where
  prime : Inside d.prime
  sampler : Inside d.sampler
  group : Cyclic g d.prime
  moves : ∀ r, hi r ≤ 1 → Moves g r
  code : Programs g d
  toDigits : ∀ X Z, MartinLof X Z →
    Finite.Implements Z d.bits (bit (name g.project (expand g Z)))
  fromDigits : ∀ X Z, MartinLof X Z →
    Finite.Implements (name g.project (expand g Z)) d.unroll (bit Z)

namespace Implementation
variable (impl : Implementation g D₀)
include impl

theorem encoded (a : MartinLof P R) : Encoding g D₀ R (expand g R) :=
  ⟨expand_inside g R,expand_range g R,impl.toDigits P R a,impl.fromDigits P R a⟩

theorem random : AE (fun Z => Encoding g D₀ Z (expand g Z)) :=
  (random_ae (blank M)).mono (fun _ h => impl.encoded h)

theorem samplersAt (P : Real M) : _root_.Edge.samplers D₀ P :=
  samplers impl.group impl.prime impl.sampler impl.moves impl.code impl.random P

theorem channel (ad : AD M) (r : MartinLof P R) (B : Real M) :
    D₀.Alphabet B R ∧ FairSides D₀ B R :=
  ⟨alphabet impl.group impl.code (impl.encoded r) (fun _ a => ⟨_,impl.encoded a⟩),
    sides ad (expandD g) (expand_range g) (packings g) impl.code (impl.encoded r) impl.random B⟩

theorem opposite_fair (ad : AD M) (a : Inside x₀) (l : Range g x₀)
    (B : Real M) (i j : N M) :
    nonsingular (fun R => Program.readout (nextName g B x₀ i j R) D₀.unroll) :=
  (label_ns ad a l impl.random B i j).2
end Implementation

theorem Fair.lift {Y : Real M → Real M} (a : Fair k Y) (g : DegreeMap J)
    (p : TLe B O) (o : StableLabel J O) :
    AE (fun Z => J (join O (join B (Y Z))) = J O) := by
  apply (a.stable g o).mono
  intro Z u
  have t : degree (join O (join B (Y Z))) = degree (join O (Y Z)) :=
    (degree_eq _ _).mpr ⟨join_le (join_l _ _) (join_le (p.trans (join_l _ _)) (join_r _ _)),
      join_le (join_l _ _) ((join_r _ _).trans (join_r _ _))⟩
  exact (g.2.2 _ _ t).trans u

theorem FairSides.labels (ad : AD M) (g : DegreeMap J) (w : FairSides D₀ B R)
    (a : StableLabel J B) (p : TLe B O) (o : StableLabel J O) :
    AE (fun Z => ∀ k, let s := D₀.seed B R Z
      J (leftAt s k) = J B ∧ J (D₀.rightAt s k) = J B ∧
      J (join O (leftAt s k)) = J O ∧ J (join O (D₀.rightAt s k)) = J O) := by
  apply all_fair ad
  · intro Γ A i y u z
    let b := RV.const (A:=A) B
    let l := Program.readoutD (RV.const (A:=A) R) (Num.const D₀.bits)
    let c := Program.readoutD z (Num.const D₀.bits)
    let r := Program.readoutD (b.join (l.join c)) (Num.const D₀.main)
    let x := b.join (permD l c u)
    let v := b.join (permD l r u)
    let h := RV.const (A:=A) O
    exact ((g.1.graph x).eq (g.1.graph b)).and (((g.1.graph v).eq (g.1.graph b)).and
      (((g.1.graph (h.join x)).eq (g.1.graph h)).and ((g.1.graph (h.join v)).eq (g.1.graph h))))
  intro i
  exact ((w.1 i).stable g a).both (((w.2 i).stable g a).both
    (((w.1 i).lift g p o).both ((w.2 i).lift g p o)))

end Product

end Directed
