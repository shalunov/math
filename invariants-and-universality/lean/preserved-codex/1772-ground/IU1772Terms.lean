import IU1772Bound
/-! Two-valued satisfaction on the represented part of the name universe. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1350000
noncomputable section
universe u
namespace MixedBV.Ground
open IUActualGroundForcing
variable {P : Type u} [Preorder P]

open EastonGround EastonBV EastonBV.Name
local notation "B" => PosetRO P
local notation "N" => Name B
namespace Stage
variable (S : Stage P)
variable {S} {G : Set S.forcing.Conditions} {x y : Name (PosetRO P)} {X Y : ZFSet.{u}}
  (hM : ModelsGround S.M) (hG : Generic S.forcing G)
local notation "Ext" => extension S.forcing G
open IUActualGroundForcing.Membership

abbrev Domain := {x : N // LocalName hG x}
def read (x : Domain hG) : ZFSet.{u} := x.property.choose
def equal (x y : Domain hG) : Prop := (S.generic hG).point.sees (beq x.val y.val)
def member (x y : Domain hG) : Prop := (S.generic hG).point.sees (mem x.val y.val)

theorem read_rep (x : Domain hG) : Represents hG x.val (read hG x) := x.property.choose_spec

theorem read_in (x : Domain hG) : read hG x ∈ Ext :=
  Represents.inside hG (read_rep hG x)

include hM in
theorem read_eq (x y : Domain hG) :
    equal hG x y ↔ read hG x = read hG y :=
  (rep_eq hM hG (read_rep hG x) (read_rep hG y)).symm

include hM in
theorem read_mem (x y : Domain hG) :
    member hG x y ↔ read hG x ∈ read hG y :=
  (rep_mem hM hG (read_rep hG x) (read_rep hG y)).symm

include hM in
theorem read_surj {z : ZFSet.{u}} (hz : z ∈ Ext) : ∃ x : Domain hG, read hG x = z := by
  obtain ⟨x,hx⟩ := (rep_iff hG).mp hz
  let a : Domain hG := ⟨x,_,hx⟩
  exact ⟨a,(rep_eq hM hG (read_rep hG a) hx).mpr
    ((S.generic hG).point.up (Internal.same _ _) (S.generic hG).point.top)⟩

def unordered (x y z : Domain hG) : Prop :=
  member hG x z ∧ member hG y z ∧ ∀ w, member hG w z → equal hG w x ∨ equal hG w y

def ordered (x y z : Domain hG) : Prop :=
  ∃ s t, unordered hG x x s ∧ unordered hG x y t ∧ unordered hG s t z

include hM in
theorem read_unordered (x y z : Domain hG) :
    unordered hG x y z ↔ BaseFormula.Unordered Ext (read hG x) (read hG y) (read hG z) := by
  unfold unordered BaseFormula.Unordered
  simp only [read_mem hM hG,read_eq hM hG]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro h w hw
    obtain ⟨v,rfl⟩ := read_surj hM hG hw
    exact h v
  · exact fun h w => h _ (read_in hG w)

include hM in
theorem read_ordered (x y z : Domain hG) :
    ordered hG x y z ↔ BaseFormula.Ordered Ext (read hG x) (read hG y) (read hG z) := by
  unfold ordered BaseFormula.Ordered
  simp only [read_unordered hM hG]
  constructor
  · rintro ⟨s,t,h⟩
    exact ⟨_,read_in hG s,_,read_in hG t,h⟩
  · rintro ⟨s,hs,t,ht,h⟩
    obtain ⟨s,rfl⟩ := read_surj hM hG hs
    obtain ⟨t,rfl⟩ := read_surj hM hG ht
    exact ⟨s,t,h⟩

def denotes (v : List (Domain hG)) : Term → Domain hG → Prop
  | .var i, z => ∃ w, v[i]? = some w ∧ equal hG w z
  | .pair a b, z => ∃ x y, denotes v a x ∧ denotes v b y ∧ ordered hG x y z

include hM in
theorem read_term (v : List (Domain hG)) (t : Term) (z : Domain hG) :
    denotes hG v t z ↔ t.Denotes Ext (v.map (read hG)) (read hG z) := by
  induction t generalizing z with
  | var i =>
    rw [denotes,Term.Denotes,List.getElem?_map,Option.map_eq_some_iff]
    simp only [read_eq hM hG]
  | pair a b ha hb =>
    rw [denotes,Term.Denotes]
    simp only [ha,hb,read_ordered hM hG]
    constructor
    · rintro ⟨x,y,h⟩
      exact ⟨_,read_in hG x,_,read_in hG y,h⟩
    · rintro ⟨x,hx,y,hy,h⟩
      obtain ⟨x,rfl⟩ := read_surj hM hG hx
      obtain ⟨y,rfl⟩ := read_surj hM hG hy
      exact ⟨x,y,h⟩

end Stage
end MixedBV.Ground
end
