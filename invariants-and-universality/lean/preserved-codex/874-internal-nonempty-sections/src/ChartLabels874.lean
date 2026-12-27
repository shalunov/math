import ChartCapacity874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open IU.SmallTests
open IU.SmallTests.DMeasure
open IU821FO (Cyl pow stretch)
open IU892Transfer (native bits Fair)
variable {X : Type u} [L.Structure X] {w mu c a b s x y K T : X}
variable (Z : IU.SmallTests.ZF X) (hw : Omega w)
local notation "R" => native Z hw

theorem partial_bits (hb : Binary b) (j : N R) (hs : MapTo s j.v b)
    (i : N R) (hi : i < j) : Get s i.v (bit (bits Z hw s) i).v := by
  obtain ⟨y,g⟩ := hs.total (show i.v ∈ₘ j.v from hi)
  have r : (val R s i).v = y := by
    let v : N R := ⟨y,Binary.subOmega Z hb hw _ (hs.range g)⟩
    rw [val,IU892Transfer.read_get Z hw hs g]
    exact congrArg N.v (asN_v v)
  rw [bits,(fnVal R s).bit_tape]
  rcases (IU892Transfer.binary_cases Z hw hb y).mp (hs.range g) with h|h
  · rw [show val R s i = 0 from N.ext (r.trans h),b0]
    exact h ▸ g
  · rw [show val R s i = 1 from N.ext (r.trans h),b1]
    exact h ▸ g

theorem same_label (hb : Binary b) (j : N R)
    (hx : MapTo x j.v b) (hy : MapTo y j.v b) (e : Cyl (bits Z hw x) j = Cyl (bits Z hw y) j) :
    x = y := by
  have a : IU821FO.Agree (bits Z hw x) (bits Z hw y) j :=
    IU821FO.agreeCyl (by rw [e]; exact IU821FO.own _ _)
  apply Z.mapExt hx.1 hy.1
  intro i hi p q g h
  let u : N R := ⟨i,hw.closed Z j.ok i hi⟩
  have r := partial_bits Z hw hb j hx u hi
  rw [a u hi] at r
  exact (hx.single g r).trans (hy.single (partial_bits Z hw hb j hy u hi) h)

theorem word_label (hb : Binary b) (j : N R) (hs : MapTo s j.v b) (hx : MapTo x w b) (p : Sub s x) :
    Cyl (bits Z hw s) j = Cyl (bits Z hw x) j := by
  apply IU821FO.cyl_eq
  intro i hi
  exact N.ext (hx.single (BM.sub_read p (partial_bits Z hw hb j hs i hi))
    (IU892Transfer.bit_get Z hw hb hx i))

theorem word_of_tape (hb : Binary b) (j : N R) (hs : PowerOf s j.v b) (hx : MapTo x w b) :
    ∃ u, u ∈ₘ s ∧ Sub u x ∧ Cyl (bits Z hw u) j = Cyl (bits Z hw x) j := by
  obtain ⟨u,g,q⟩ := BM.restrict_script Z hx (hw.closed Z j.ok)
  exact ⟨u,(hs u).mpr g,q,word_label Z hw hb j g hx q⟩

#print axioms same_label
#print axioms word_label
#print axioms word_of_tape
end IU874.Link
