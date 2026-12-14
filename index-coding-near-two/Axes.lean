module

public import Tiles

/-! A polymatroid converse for finite zero-error index coding. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 860000
noncomputable section
namespace Index
open Real Finset
open scoped Classical
variable {I J : Type*} [DecidableEq I] {G : Graph I} {R : ℝ}

variable {i j k : I}

variable {d n m : ℕ}

namespace Tile
variable (F : Type*) [Field F] (s : Tile d n)

def coord (sz : ℕ → Prop) : Submodule F (packets F n) where
  carrier := {x | ∀ i : Fin n, sz i.val → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by intro x y hx hy i hi; simp [hx i hi,hy i hi]
  smul_mem' := by intro a x hx i hi; simp [hx i hi]

def left := coord (n:=n) F (fun i => i ∉ s.pts)
def right := coord (n:=n) F (fun i => i ∈ s.pts)

def axis : Frame F (packets F n) where
  X := s.left F
  Y := s.right F
  split := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hy
      ext i
      by_cases h : i.val ∈ s.pts
      · exact hy i h
      · exact hx i h
    · rw [codisjoint_iff,eq_top_iff]
      intro x _
      let v : packets F n := fun i => if i.val ∈ s.pts then x i else 0
      apply Submodule.mem_sup.mpr
      refine ⟨v,fun i hi => by simp [v,hi],x-v,fun i hi => ?_,by rw [add_comm,sub_add_cancel]⟩
      simp [v,hi]

def equiv : (↥s.pts → F) ≃ₗ[F] s.left F where
  toFun x := ⟨fun i => if h : i.val ∈ s.pts then x ⟨i.val,h⟩ else 0,fun i hi => by simp [hi]⟩
  invFun y i := y.val ⟨i.val,s.bound i.val i.property⟩
  left_inv x := by ext i; simp [i.property]
  right_inv y := by
    apply Subtype.ext
    ext i
    by_cases hi : i.val ∈ s.pts
    · simp [hi]
    · simp [hi,y.property i hi]
  map_add' x y := by
    apply Subtype.ext
    ext i
    by_cases hi : i.val ∈ s.pts <;> simp [hi]
  map_smul' a x := by
    apply Subtype.ext
    ext i
    by_cases hi : i.val ∈ s.pts <;> simp [hi]

def node : Component F d n := ⟨s.axis F,by
  change Module.finrank F (s.left F) = d
  rw [← (s.equiv F).finrank_eq,Module.finrank_pi,Fintype.card_coe,s.card]⟩

lemma below (t : Tile d n) (h : Disjoint s.pts t.pts) : s.left F ≤ t.right F := by
  intro x hx i hi
  exact hx i (fun he => disjoint_left.mp h he hi)

lemma separated (t : Tile d n) (hd : 0 < d) (h : Disjoint s.pts t.pts) :
    Missing (component F d n) (s.node F) (t.node F) := by
  have hh : (s.node F).val.cross (t.node F).val := ⟨s.below F t h,t.below F s h.symm⟩
  exact ⟨cross_distinct hd hh,fun h' => h'.2 hh⟩
end Tile
end Index
