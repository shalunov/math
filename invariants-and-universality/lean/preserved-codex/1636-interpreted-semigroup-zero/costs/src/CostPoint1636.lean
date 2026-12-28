import CostLaws1636

/-! A one-element model of all three reduct classes for unused indices
of a family of length exactly θ. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}

theorem one_mem {x y : Obj U} : x ∈ onePoint y ↔ x = y := by
  rw [onePoint,mem_adj,or_iff_left (not_null U x)]

theorem one_map {x y D : Obj U} (h : y ∈ D) :
    Inj (onePoint (opair x y)) (onePoint x) D := by
  refine ⟨⟨fun z hz => ?_,?_⟩,fun p hp q hq _ _ _ => (one_mem.mp hp).trans (one_mem.mp hq).symm⟩
  · rw [one_mem.mp hz];exact (pair_iff U ..).mpr ⟨one_mem.mpr rfl,h⟩
  · intro a ha
    rw [one_mem.mp ha]
    exact ⟨y,⟨h,one_mem.mpr rfl⟩,fun _ k => ((opair_eq U).mp (one_mem.mp k.2)).2⟩

theorem point_reducts (U : Ultra A) :
    ∃ D F : Obj U, SmallReduct GroupReduct D F F ∧ SmallReduct LieReduct D F F ∧
      SmallReduct SemigroupReduct D F F := by
  let e := null U
  let D := onePoint e
  let F := onePoint (opair (opair e e) e)
  have m : e ∈ D := one_mem.mpr rfl
  have r : product D D = onePoint (opair e e) := by
    refine ext U fun z => ?_
    rw [one_mem]
    constructor
    · intro hz
      obtain ⟨a,ha,b,hb,rfl⟩ := (prod_iff U ..).mp hz
      rw [one_mem.mp ha,one_mem.mp hb]
    · rintro rfl
      exact (pair_iff U ..).mpr ⟨m,m⟩
  have f : Binary D F := by
    rw [Binary,r];exact (one_map m).1
  have small : ∃ J, Inj J D (reals U) := ⟨_,one_map (tag_empty U)⟩
  have law (p q) : Identity3 D F F e p q := by
    intro x hx y hy z hz w
    obtain ⟨a,ha,pa⟩ := Eval3.total f f m hx hy hz p
    obtain ⟨b,hb,qb⟩ := Eval3.total f f m hx hy hz q
    rw [one_mem.mp ha] at pa
    rw [one_mem.mp hb] at qb
    exact ⟨fun h => (Eval3.unique f f p h pa).symm ▸ qb,
      fun h => (Eval3.unique f f q h qb).symm ▸ pa⟩
  have gr : GroupAt D F e := by
    refine ⟨m,law _ _,law _ _,law _ _,fun a ha => ?_⟩
    rw [one_mem.mp ha]
    exact ⟨_,m,one_mem.mpr rfl,one_mem.mpr rfl⟩
  exact ⟨D,F,⟨f,f,⟨rfl,e,gr⟩,small⟩,
    ⟨f,f,⟨e,gr,law _ _,law _ _,law _ _,law _ _,law _ _⟩,small⟩,
    ⟨f,f,⟨rfl,law _ _⟩,small⟩⟩
end IU.Model1636.Extension
