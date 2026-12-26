import IU1643Preservation
import IUValuation

namespace InvariantsUniversality.FixedMoving.Iteration
open Cardinal Order InvariantsUniversality.MissingColors
noncomputable section
open scoped Classical

open FOL
variable {D : Book} {M : Set V} {G : Set P}

def πM (M : Set V) (x : V) : V :=
  ZFSet.range fun z : {t : ↥x // t.val ∈ M} => πM M z.val.val
termination_by x
decreasing_by exact z.val.property

theorem mem_π (M : Set V) (x y : V) :
    y ∈ πM M x ↔ ∃ z ∈ M, z ∈ x ∧ πM M z = y := by
  rw [πM,ZFSet.mem_range]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,z.property,z.val.property,rfl⟩
  · rintro ⟨z,hz,h,rfl⟩
    exact ⟨⟨⟨z,h⟩,hz⟩,rfl⟩

theorem ext_M (g : Ground D M G) {x y : V} (hx : x ∈ M) (hy : y ∈ M)
    (h : ∀ z ∈ M, z ∈ x ↔ z ∈ y) : x = y := by
  have a := g.axioms _ (Or.inl ZFC.ext) [x,y] (by simp [elem,hx,hy])
  exact a fun z hz b => b (h z hz).mp (h z hz).mpr

theorem π_inj (g : Ground D M G) {x y : V} (hx : x ∈ M) (hy : y ∈ M)
    (h : πM M x = πM M y) : x = y := by
  induction x using ZFSet.inductionOn generalizing y with
  | h x ih =>
    apply ext_M g hx hy
    intro z hz
    constructor
    · intro a
      obtain ⟨w,hw,b,e⟩ := (mem_π M y _).mp
        (h ▸ (mem_π M x _).mpr ⟨z,hz,a,rfl⟩ : πM M z ∈ πM M y)
      exact (ih z a hz hw e.symm).symm ▸ b
    · intro b
      obtain ⟨w,hw,a,e⟩ := (mem_π M x _).mp
        (h.symm ▸ (mem_π M y _).mpr ⟨z,hz,b,rfl⟩ : πM M z ∈ πM M x)
      exact ih w a hw hz e ▸ a

theorem π_mem (g : Ground D M G) {x : V} (hx : x ∈ M) (y : V) :
    πM M x ∈ πM M y ↔ x ∈ y := by
  rw [mem_π]
  constructor
  · rintro ⟨z,hz,a,e⟩
    exact π_inj g hz hx e ▸ a
  · exact fun a => ⟨_,hx,a,rfl⟩

theorem π_empty (M : Set V) : πM M ∅ = ∅ := by
  apply ZFSet.ext
  simp [mem_π]

theorem π_insert {x : V} (hx : x ∈ M) (y : V) :
    πM M (insert x y) = insert (πM M x) (πM M y) := by
  apply ZFSet.ext
  intro z
  rw [mem_π,ZFSet.mem_insert_iff,mem_π]
  constructor
  · rintro ⟨w,hw,a,rfl⟩
    rcases ZFSet.mem_insert_iff.mp a with rfl|a
    · exact Or.inl rfl
    · exact Or.inr ⟨_,hw,a,rfl⟩
  · rintro (rfl|⟨w,hw,a,rfl⟩)
    · exact ⟨_,hx,ZFSet.mem_insert ..,rfl⟩
    · exact ⟨_,hw,ZFSet.mem_insert_iff.mpr (Or.inr a),rfl⟩

theorem π_pair (g : Ground D M G) {x y : V} (hx : x ∈ M) (hy : y ∈ M) :
    πM M (ZFSet.pair x y) = ZFSet.pair (πM M x) (πM M y) := by
  have a : ({x} : V) ∈ M := g.elementary.terms [x] (by simp [elem,hx]) (.ins (.v 0) .nil)
  have b : ({x,y} : V) ∈ M := g.elementary.terms [x,y] (by simp [elem,hx,hy])
    (.ins (.v 0) (.ins (.v 1) .nil))
  change πM M (insert ({x} : V) (insert ({x,y} : V) ∅)) = _
  rw [π_insert a,π_insert b,π_empty]
  have one (w : V) (h : w ∈ M) : πM M {w} = ({πM M w} : V) := by
    change πM M (insert w ∅) = _
    rw [π_insert h,π_empty]
    rfl
  rw [one x hx,π_insert hx,one y hy]
  rfl

def world (g : Ground D M G) : V := by
  have : Countable M := g.small.to_subtype
  have : Small.{0} M := small_of_injective (Countable.exists_injective_nat M).choose_spec
  exact ZFSet.range fun z : M => πM M z.val

theorem mem_world (g : Ground D M G) (z : V) : z ∈ world g ↔ ∃ x ∈ M, πM M x = z := by
  have : Countable M := g.small.to_subtype
  have : Small.{0} M := small_of_injective (Countable.exists_injective_nat M).choose_spec
  rw [world,ZFSet.mem_range]
  simp

theorem π_world (g : Ground D M G) {x : V} (h : x ∈ M) : πM M x ∈ world g :=
  (mem_world g _).mpr ⟨x,h,rfl⟩

theorem world_down (g : Ground D M G) {x y : V} (hy : y ∈ world g) (hx : x ∈ y) :
    x ∈ world g := by
  obtain ⟨z,_,rfl⟩ := (mem_world g _).mp hy
  obtain ⟨w,hw,_,rfl⟩ := (mem_π M _ _).mp hx
  exact π_world g hw

end
end InvariantsUniversality.FixedMoving.Iteration
