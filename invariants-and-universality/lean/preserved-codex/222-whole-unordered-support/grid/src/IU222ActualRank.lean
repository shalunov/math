import IU222BookedRisk
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Stopping
set_option maxHeartbeats 6500000
variable {P Q U : Real M → Prop} {X Y : Real M → Real M} {J F H : Real M → N M}
    {T : N M → Real M → Prop} {B R : N M → Real M → N M}
    {a b c d i j k m n o l q z : N M} {r s : Real M}


open Directions
variable {G : M.obj} {x C E u v : Real M} {f g : Fn M}
    {J₀ L T₀ U₀ V₀ : N M → Real M → N M} {W : Stream M} {h : N M}

open IU863.Labels.Walsh Lean.Grind.OrderedRing
open Switch (nweight)
set_option maxHeartbeats 9000000
variable {W₀ : N M → N M → Real M → N M}

open Likelihood

def actual (P : Real M → Prop) (X Y : Real M → Real M) (o d z j : N M) (r : Real M) :=
  digitScore P X Y o d z j (digitWord o d j (X r)) r

theorem actualD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d : N M) : Bank M (actual P X Y o d) :=
  fun z i r => scoreD p x y o d z i
    (cylD (lettersD (Num.const _) (Num.const _) i (x r)) (Num.const _)) r

theorem actual_read (P : Real M → Prop) (X Y : Real M → Real M) (o d j a b : N M)
    (r : Real M) :
    Predicts P X Y (digitTest X) (digitQuery o d j (digitWord o d j (X r))) a b (baseAt o d j) r ↔
      Part P X Y (X r) (Y r) (baseAt o d j) d a b := by
  apply congr_read
  intro t z
  rw [digit_test_iff X (X r) t o d j z,base_s]
  exact (part_test X (X r) t _ _ (agreeCyl z)).symm

theorem actual_upper (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d z j : N M) (r : Real M) :
    ¬Part P X Y (X r) (Y r) (baseAt o d j) d (actual P X Y o d z j r) z :=
  fun h => (rank_spec p x y (digitTests x) _ _ _ r).1.1
    ((actual_read _ _ _ _ _ _ _ _ _).mpr h)

theorem actual_lower (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (l : a < actual P X Y o d z j r) :
    Part P X Y (X r) (Y r) (baseAt o d j) d a z :=
  (actual_read _ _ _ _ _ _ _ _ _).mp
    (not_not.mp ((rank_spec p x y (digitTests x) _ _ _ r).1.2 a l))

def inBand (P : Real M → Prop) (X Y : Real M → Real M) (o d i : N M) (r : Real M) :=
  Band (pow d) (Part P X Y (X r) (Y r) (baseAt o d i) d)

theorem inBandD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d : N M) : ChoiceDef M (inBand P X Y o d) := by
  intro Γ A i r u l
  have f (a b : N M) : D A (fun t =>
      Part P X Y (X (r t)) (Y (r t)) (baseAt o d (i t)) d a b) := by
    let v := (Num.const d (A:=A))
    let m := baseD (Num.const o) v u
    let z := Num.const 0 (A:=A)
    let j := cylD (lettersD m v z (x l)) v
    exact aboveD p x y (digitTests x) ((m.cp v).cp (z.cp j)) (cylD (x l) m)
      (Num.const a) (Num.const b) (y l)
  exact (f _ _).or ((f _ _).and (f _ _).neg)

end Stopping
end IU222FO.Decode
