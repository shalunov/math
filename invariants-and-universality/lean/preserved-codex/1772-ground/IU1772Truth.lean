import IU1772Terms
/-! The full first-order membership language of the supplied ground package.
Quantifiers range over locally represented names. No completeness of the
generic filter for external joins is used. -/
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

def sat (v : List (Domain hG)) : Formula → Prop
  | .eq a b => ∃ x y, denotes hG v a x ∧ denotes hG v b y ∧ equal hG x y
  | .mem a b => ∃ x y, denotes hG v a x ∧ denotes hG v b y ∧ member hG x y
  | .conj a b => sat v a ∧ sat v b
  | .disj a b => sat v a ∨ sat v b
  | .imp a b => sat v a → sat v b
  | .iff a b => sat v a ↔ sat v b
  | .neg a => ¬ sat v a
  | .all a => ∀ x, sat (x :: v) a
  | .ex a => ∃ x, sat (x :: v) a
  | .ball t a => ∃ y, denotes hG v t y ∧ ∀ x, member hG x y → sat (x :: v) a
  | .bex t a => ∃ y, denotes hG v t y ∧ ∃ x, member hG x y ∧ sat (x :: v) a

include hM in
theorem read_formula (v : List (Domain hG)) (φ : Formula) :
    sat hG v φ ↔ φ.Realize Ext (v.map (read hG)) := by
  induction φ generalizing v with
  | eq a b =>
    rw [sat,Formula.Realize]
    simp only [read_term hM hG,read_eq hM hG]
    constructor
    · rintro ⟨x,y,h⟩
      exact ⟨_,read_in hG x,_,read_in hG y,h⟩
    · rintro ⟨x,hx,y,hy,h⟩
      obtain ⟨x,rfl⟩ := read_surj hM hG hx
      obtain ⟨y,rfl⟩ := read_surj hM hG hy
      exact ⟨x,y,h⟩
  | mem a b =>
    rw [sat,Formula.Realize]
    simp only [read_term hM hG,read_mem hM hG]
    constructor
    · rintro ⟨x,y,h⟩
      exact ⟨_,read_in hG x,_,read_in hG y,h⟩
    · rintro ⟨x,hx,y,hy,h⟩
      obtain ⟨x,rfl⟩ := read_surj hM hG hx
      obtain ⟨y,rfl⟩ := read_surj hM hG hy
      exact ⟨x,y,h⟩
  | conj a b ha hb | disj a b ha hb | imp a b ha hb | iff a b ha hb =>
    rw [sat,Formula.Realize,ha,hb]
  | neg a ha => rw [sat,Formula.Realize,ha]
  | all a ha =>
    rw [sat,Formula.Realize]
    simp only [ha,List.map_cons]
    constructor
    · intro h x hx
      obtain ⟨x,rfl⟩ := read_surj hM hG hx
      exact h x
    · exact fun h x => h _ (read_in hG x)
  | ex a ha =>
    rw [sat,Formula.Realize]
    simp only [ha,List.map_cons]
    constructor
    · rintro ⟨x,h⟩
      exact ⟨_,read_in hG x,h⟩
    · rintro ⟨x,hx,h⟩
      obtain ⟨x,rfl⟩ := read_surj hM hG hx
      exact ⟨x,h⟩
  | ball t a ha =>
    rw [sat,Formula.Realize]
    simp only [ha,List.map_cons,read_term hM hG,read_mem hM hG]
    constructor
    · rintro ⟨y,hy,h⟩
      refine ⟨_,read_in hG y,hy,?_⟩
      intro x hx
      obtain ⟨x,rfl⟩ := read_surj hM hG hx
      exact h x
    · rintro ⟨y,hy,k,h⟩
      obtain ⟨y,rfl⟩ := read_surj hM hG hy
      exact ⟨y,k,fun x => h _ (read_in hG x)⟩
  | bex t a ha =>
    rw [sat,Formula.Realize]
    simp only [ha,List.map_cons,read_term hM hG,read_mem hM hG]
    constructor
    · rintro ⟨y,hy,x,h⟩
      exact ⟨_,read_in hG y,hy,_,read_in hG x,h⟩
    · rintro ⟨y,hy,k,x,hx,h⟩
      obtain ⟨x,rfl⟩ := read_surj hM hG hx
      obtain ⟨y,rfl⟩ := read_surj hM hG hy
      exact ⟨y,k,x,h⟩
end Stage
end MixedBV.Ground
end
