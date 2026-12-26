import IU892Tapes
import IU892Determinacy
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000
noncomputable section
namespace IU892Transfer
open IU.SmallTests
open IU823FO (N cp Num FnV RV)
open IU821FO (OpenAt AllOpen)
universe u
variable {X : Type u} [L.Structure X] {w c x a : X}
variable (Z : ZF X) (hw : Omega w)
local notation "B" => native Z hw
local notation "Tape" => IU823FO.Real B

def BitRow (C : Tape) (j : N B) (x : X) :=
  ∀ k, OpenAt C (cp 0 (cp j k)) (bits Z hw x)
def BitSet (C : Tape) (x : X) := ∃ j, BitRow Z hw C j x
def ExceptSet (E : Tape) (x : X) := AllOpen E (bits Z hw x)

theorem open_family (C : Tape) :
    Family B (fun j x => OpenAt C j (bits Z hw x)) :=
  fun i x => IU821FO.openD (RV.const C) i (FnV.rd x).tape

theorem bit_family (C : Tape) (j : N B) :
    Family B (fun k x => OpenAt C (cp 0 (cp j k)) (bits Z hw x)) :=
  fun i x => IU821FO.openD (RV.const C) ((Num.const 0).cp ((Num.const j).cp i)) (FnV.rd x).tape

theorem row_family (C : Tape) : Family B (BitRow Z hw C) := by
  intro Γ A n x i y
  unfold BitRow
  apply IU823FO.D.allN
  exact IU821FO.openD (RV.const C)
    ((Num.const 0).cp (i.up.cp (Num.norm (IU823FO.V.last _)))) (FnV.rd y.up).tape

theorem make_bit (hc : CantorSpace c w) (C : Tape) :
    ∃ b, Region c (BitSet Z hw C) b ∧ BorelSet b c w := by
  have d : IU823FO.D (IU823FO.base B) (BitSet Z hw C) := by
    unfold BitSet
    apply IU823FO.D.exN
    exact row_family Z hw C (Num.norm (IU823FO.V.last _)) (IU823FO.V.root B).up
  obtain ⟨b,hb⟩ := IU823FO.sep c d
  refine ⟨b,hb,(countable_rows Z hw (row_family Z hw C) ?_).2 b hb⟩
  intro j
  exact (countable_rows Z hw (bit_family Z hw C j) (fun k _ h =>
    DMeasure.open_borel Z hw hc (open_row Z hw hc C _ h))).1

theorem make_except (hc : CantorSpace c w) (E : Tape) :
    ∃ e, Region c (ExceptSet Z hw E) e ∧ BorelSet e c w := by
  have d : IU823FO.D (IU823FO.base B) (ExceptSet Z hw E) :=
    IU821FO.allOpenD (RV.const E) (FnV.rd (IU823FO.V.root B)).tape
  obtain ⟨e,he⟩ := IU823FO.sep c d
  exact ⟨e,he,(countable_rows Z hw (open_family Z hw E) (fun j _ h =>
    DMeasure.open_borel Z hw hc (open_row Z hw hc E j h))).1 _ he⟩

theorem original_indicator (ad : AD w) (hc : CantorSpace c w) (ha : Sub a c) :
    ∃ T R G : X, ∃ C E : Tape, ∃ b e : X,
      (∀ x, x ∈ₘ c → ((bits Z hw x).v ∈ₘ T ↔ x ∈ₘ a)) ∧
      IU821FO.Typed B R ∧ IU821FO.Total B R ∧
      (∀ u v : Tape, IU821FO.Rel R u v ↔ IU892IndicatorBridge.Flag T u v) ∧
      IU821FO.Borel G C ∧ IU821FO.Small E ∧
      (∀ u v : Tape, ¬ AllOpen E u → IU821FO.Rel G u v → IU821FO.Rel R u v) ∧
      Region c (BitSet Z hw C) b ∧ BorelSet b c w ∧
      Region c (ExceptSet Z hw E) e ∧ BorelSet e c w ∧
      ∀ x, (¬ x ∈ₘ e) → (x ∈ₘ a ↔ x ∈ₘ b) := by
  obtain ⟨T,_,ht⟩ := bits_image Z hw hc ha
  obtain ⟨R,G,C,E,t,u,f,g,h,matchG,r⟩ :=
    IU892IndicatorBridge.coded_indicator B (native_AD Z hw ad) T
  obtain ⟨b,rb,hb⟩ := make_bit Z hw hc C
  obtain ⟨e,re,he⟩ := make_except Z hw hc E
  refine ⟨T,R,G,C,E,b,e,ht,t,u,f,g,h,matchG,rb,hb,re,he,fun x hx => ?_⟩
  by_cases hxc : x ∈ₘ c
  · have nx : ¬ AllOpen E (bits Z hw x) := fun d => hx ((re x).mpr ⟨hxc,d⟩)
    exact (ht x hxc).symm.trans ((r (bits Z hw x) nx).trans
      ((rb x).trans (and_iff_right hxc)).symm)
  exact iff_of_false (fun d => hxc (ha x d)) (fun d => hxc (hb.1 x d))

#check original_indicator
#print axioms original_indicator
end IU892Transfer
