import GeneratedBorel1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (U : Space M) {X Y Z W D A B E P G K F S H I L R J Q V T C O a b c n i j k m x y z w : ZFSet.{u}}
variable (p : GateFrame M a b Y)

variable {left : Bool}

def UnitWire (n : ZFSet.{u}) (l : Bool) := if l then prod omega {n} else ∅

theorem unit_iff (u : i ∈ omega) :
    pair i j ∈ UnitWire n left ↔ left = true ∧ j = n := by
  cases left <;> simp [UnitWire,u]

include U p in
theorem unit_wire (m : n ∈ omega) (l : Bool) : UnitWire n l ∈ p.V := by
  cases l
  · exact (p.mat.2 _).mpr ⟨U.down p.wm omega_zero,null_sub _⟩
  refine (p.mat.2 _).mpr ⟨U.prod p.wm (singleton_in U (U.down p.wm m)),?_⟩
  intro z i
  obtain ⟨_,j,_,y,rfl⟩ := mem_prod.mp i
  exact pair_mem_prod.mpr ⟨j,(mem_singleton.mp y).symm ▸ m⟩

include U p in
theorem trivial_grade : ∃ F ∈ p.T, Graded a F ∅ := by
  have m := U.down p.wm omega_zero
  let F := prod omega ({∅} : ZFSet.{u})
  have fm := U.prod p.wm (singleton_in U m)
  refine ⟨F,(p.ranks.2 _).mpr ⟨fm,?_,?_⟩,fun _ _ _ _ t => (notMem_empty _ t).elim⟩
  · intro z i
    obtain ⟨_,j,_,y,rfl⟩ := mem_prod.mp i
    exact pair_mem_prod.mpr ⟨j,(mem_singleton.mp y).symm ▸ p.zero⟩
  intro i u
  exact ⟨_,pair_mem_prod.mpr ⟨u,mem_singleton.mpr rfl⟩,
    fun _ t => mem_singleton.mp (pair_mem_prod.mp t).2⟩

theorem unit_law (m : n ∈ omega) (u : i ∈ omega) :
    (∃ k ∈ omega,
      (pair i k ∈ (∅ : ZFSet.{u}) ∧ k ∈ S) ∨ (pair i k ∈ UnitWire n left ∧ k ∈ x) ∨
      (pair i k ∈ UnitWire n (!left) ∧ k ∈ y)) ↔
      (if left then n ∈ x else n ∈ y) := by
  cases left <;> simp [unit_iff u,m]

include U p in
theorem cylinder_program (m : n ∈ omega) (l : Bool) :
    Programmed a Y p.V p.T (squareCompl Y (cylinderBit Y n l)) := by
  obtain ⟨F,k,g⟩ := trivial_grade U p
  refine ⟨_,(p.mat.2 _).mpr ⟨U.down p.wm omega_zero,null_sub _⟩,
    _,unit_wire U p m l,_,unit_wire U p m (!l),_,k,g,?_⟩
  intro x i y j
  have e : pair x y ∈ squareCompl Y (cylinderBit Y n l) ↔
      ¬ (if l then n ∈ x else n ∈ y) :=
    (square_compl i j).trans (not_congr (rel_mem.trans
      ((and_iff_right i).trans (and_iff_right j))))
  by_cases a : if l then n ∈ x else n ∈ y
  · refine ⟨∅,(p.pow.2 _).mpr ⟨U.down p.wm omega_zero,null_sub _⟩,fun _ u =>
      iff_of_false (notMem_empty _) (fun t => t ((unit_law m u).mpr a)),?_⟩
    exact iff_of_false (notMem_empty _) (fun u => (e.mp u) a)
  refine ⟨omega,(p.pow.2 _).mpr ⟨p.wm,fun _ i => i⟩,fun _ u =>
    iff_of_true u (fun t => a ((unit_law m u).mp t)),iff_of_true omega_zero (e.mpr a)⟩

include U in
theorem basic_mem (ym : Y ∈ M) (nm : n ∈ M) (l : Bool) :
    cylinderBit Y n l ∈ M ∧ cylinderBit Y n l ⊆ prod Y Y := by
  have u := two nm nm
  have v := (u.cons ym).cons ym
  refine ⟨?_,?_⟩
  · cases l <;> apply relation_mem U ym ym u <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      space_def U v
  intro x i
  unfold cylinderBit relation at i
  exact (mem_sep.mp i).1

end IU1634.Internal
