import Directed.Group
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

open Letter PrimeRow Tower
open LeastPredecessor.Internal _root_.Edge FirstJump.Minima.Internal Design
variable {O : Real M}

def letters (M : Model.{u}) := (Alt.tower M).table

def design (M : Model.{u}) := (Alt.tower M).implemented.choose

theorem prime_table (M : Model.{u}) : (design M).prime = sequence :=
  (Alt.tower M).implemented.choose_spec.1

theorem concrete (M : Model.{u}) : Implementation (letters M) (design M) :=
  (Alt.tower M).implemented.choose_spec.2

theorem inactive_product (h : hi r ≤ 1) (i x y : N M) :
    (letters M).mul (cp (cell r i) (cp 0 (cp x y))) = Alt.mul (sequence r) x y := by
  change atRow (Alt.tower M).program (cell r i) 0 x y = _
  rw [program_at]
  simp only [operate,row,cell,hi_cp,lo_cp,ite_true,ite_eq_left h]
  rfl

theorem auxiliary_product (h : hi k ≠ 0) (b x y : N M) :
    (letters M).size k = order (Letter.five M) ∧
    (letters M).mul (cp k (cp b (cp x y))) = Alt.mul (Letter.five M) x y := by
  change Letter.size k = _ ∧ atRow (Alt.tower M).program k b x y = _
  rw [Letter.size,program_at,operate,ite_eq_right h,ite_eq_right h]
  exact ⟨rfl,rfl⟩

theorem active_product (h : hi r ≤ 1) (i x y : N M) :
    (letters M).size (cell r i) = times (sequence r) (width r) ∧
    (letters M).mul (cp (cell r i) (cp 1 (cp x y))) =
      Letter.pack (width r) (cyc (sequence r) (block (width r) x) (block (width r) y))
        (Alt.mul (IU823FO.pred (sequence r)) (Letter.offset (width r) x) (Letter.offset (width r) y)) :=
  ⟨size_prod h i,(Alt.tower M).active h i x y⟩

theorem actual_channel (ad : AD M) (h : MartinLof P R) (B : Real M) :
    (design M).Alphabet B R ∧ FairSides (design M) B R :=
  (concrete M).channel ad h B

theorem actual_conditional (ad : AD M) (a : Inside x₀) (l : Range (letters M) x₀)
    (B : Real M) (i j : N M) :
    nonsingular (fun R => Program.readout (nextName (letters M) B x₀ i j R) (design M).unroll) :=
  (concrete M).opposite_fair ad a l B i j

theorem actual_samplers (P : Real M) : _root_.Edge.samplers (design M) P :=
  (concrete M).samplersAt P

theorem actual_meets (ad : AD M) (u : DegreeMap J) (d : High J P C)
    (p : TLe C B) (q : Root J P B R) (w : StableLabel J B) :
    AE (fun Z => ∀ i j, let s := (design M).seed B R Z
      Inverse.glb (leftAt s i) ((design M).rightAt s j) B) :=
  meets ad u d p q w (concrete M)

theorem actual_records (ad : AD M) (u : DegreeMap J) (d : High J P C)
    (p : TLe C B) (q : Root J P B R) (w : StableLabel J B)
    (b : TLe B O) (o : StableLabel J O) (e : J O = J B) :
    AE (RecordsAt (design M) J P C B O R) ∨ ∃ i j, obstruction (design M) O B P i j :=
  records ad u d p q w b o e (concrete M)

end Product

end Directed
