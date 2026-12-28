import ProgramUnion1634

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

def cylinderBit (Y n : ZFSet.{u}) (left : Bool) :=
  relation Y Y (fun x y => if left then n ∈ x else n ∈ y)

def squareCompl (Y A : ZFSet.{u}) := ZFSet.sep (fun z => z ∉ A) (prod Y Y)

def countableJoin (Y Z S : ZFSet.{u}) :=
  ZFSet.sep (fun z => ∃ i ∈ omega, ∃ A ∈ Z, pair i A ∈ S ∧ z ∈ A) (prod Y Y)

/-- A σ-algebra on the internal square containing every coordinate cylinder.
    Its sequences are the actual functions of the model. -/
structure CylinderAlgebra (M Y Z : ZFSet.{u}) : Prop where
  sets : ∀ A ∈ Z, A ⊆ prod Y Y
  basic : ∀ n ∈ omega, ∀ l, cylinderBit Y n l ∈ Z
  compl : ∀ A ∈ Z, squareCompl Y A ∈ Z
  join : ∀ S ∈ M, IsFunc omega Z S → countableJoin Y Z S ∈ Z

def SquareBorelSet (M Y A : ZFSet.{u}) := A ∈ M ∧ A ⊆ prod Y Y ∧
  ∀ Z ∈ M, CylinderAlgebra M Y Z → A ∈ Z

def BorelDecoder (M Y D : ZFSet.{u}) :=
  D ∈ M ∧ IsFunc (prod Y Y) Y D ∧ ∀ n ∈ omega,
    SquareBorelSet M Y (relation Y Y (fun x y => ∃ t ∈ Y, pair (pair x y) t ∈ D ∧ n ∈ t))

include U in
theorem compl_mem (ym : Y ∈ M) (am : A ∈ M) : squareCompl Y A ∈ M :=
  coded U (U.prod ym ym) (two am am) (by space_def U (two am am))

include U in
theorem join_mem (ym : Y ∈ M) (zm : Z ∈ M) (wm : omega ∈ M) (sm : S ∈ M) :
    countableJoin Y Z S ∈ M := by
  have w := (two zm wm).cons sm
  exact coded U (U.prod ym ym) w (by space_def U w; exact input.up.up)

theorem square_compl (i : x ∈ Y) (j : y ∈ Y) :
    pair x y ∈ squareCompl Y A ↔ pair x y ∉ A :=
  mem_sep.trans (and_iff_right (pair_mem_prod.mpr ⟨i,j⟩))

theorem square_double (k : A ⊆ prod Y Y) : squareCompl Y (squareCompl Y A) = A := by
  apply ZFSet.ext
  intro z
  rw [squareCompl,mem_sep,squareCompl,mem_sep]
  exact ⟨fun ⟨u,t⟩ => Classical.byContradiction (fun n => t ⟨u,n⟩),
    fun u => ⟨k u,fun e => e.2 u⟩⟩

structure ProgramFamily (p : GateFrame M a b Y) (Z : ZFSet.{u}) : Prop where
  mem : Z ∈ M
  sets : ∀ A, A ∈ Z ↔ A ∈ M ∧ A ⊆ prod Y Y ∧ Programmed a Y p.V p.T A
  bound : Below M Y b

variable {p} (h : ProgramFamily p Z)

include U h in
theorem ProgramFamily.nor (sm : S ∈ M) (s : IsFunc omega Z S) (am : A ∈ M)
    (t : A ⊆ prod Y Y) (k : NorSet Y Z S A) : A ∈ Z := by
  obtain ⟨_,d⟩ := batch_exists U p h.mem (fun _ i => ((h.sets _).mp i).2.2) sm s
  obtain ⟨_,_,_,_,e⟩ := d.extract U
  exact (h.sets _).mpr ⟨am,t,e.combine U h.bound am k⟩

include U h in
theorem ProgramFamily.compl (m : A ∈ Z) : squareCompl Y A ∈ Z := by
  let S := relation omega Z (fun _ y => y = A)
  have am := U.down h.mem m
  have v := two am am
  have z := (v.cons h.mem).cons p.wm
  have sm : S ∈ M := relation_mem U p.wm h.mem v (by space_def U z)
  have s : IsFunc omega Z S := ⟨fun _ e => (mem_sep.mp e).1,fun _ l =>
    ⟨_,rel_mem.mpr ⟨l,m,rfl⟩,fun _ r => (rel_mem.mp r).2.2⟩⟩
  refine h.nor U sm s (compl_mem U p.pow.1 am) (fun _ t => (mem_sep.mp t).1) ?_
  intro x i y j
  rw [square_compl i j]
  apply not_congr
  refine ⟨fun t => ⟨_,omega_zero,_,m,rel_mem.mpr ⟨omega_zero,m,rfl⟩,t⟩,?_⟩
  rintro ⟨_,_,_,_,r,t⟩
  exact (rel_mem.mp r).2.2 ▸ t

include U h in
theorem ProgramFamily.join (sm : S ∈ M) (s : IsFunc omega Z S) : countableJoin Y Z S ∈ Z := by
  have m := join_mem U p.pow.1 h.mem p.wm sm
  have r : countableJoin Y Z S ⊆ prod Y Y := by
    intro _ i
    unfold countableJoin at i
    exact (mem_sep.mp i).1
  have k : squareCompl Y (countableJoin Y Z S) ∈ Z := by
    refine h.nor U sm s (compl_mem U p.pow.1 m) (fun _ t => (mem_sep.mp t).1) ?_
    intro x i y j
    rw [square_compl i j]
    exact not_congr (mem_sep.trans (and_iff_right (pair_mem_prod.mpr ⟨i,j⟩)))
  exact square_double r ▸ h.compl U k

end IU1634.Internal
