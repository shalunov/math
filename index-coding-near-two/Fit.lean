module

public import Frames

/-! Geometric index coding: the incidence graph and equivariant fits. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Index
open Module Spectral
variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {d b : ℕ}

structure Fit (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    (d : ℕ) (K E : Type*) [Field K] [AddCommGroup E] [Module K E] (b : ℕ) where
  piece : Node F V d → Submodule K E
  rank : ∀ i, finrank K (piece i) = b
  separate : ∀ i, Disjoint (piece i) (⨆ j : Node F V d, ⨆ _ : i.val.cross j.val, piece j)

def boxes {ι : Type*} (f : ι → Submodule K E) : Submodule K (ι → E) where
  carrier := { x | ∀ i, x i ∈ f i }
  zero_mem' i := (f i).zero_mem
  add_mem' ha hb i := (f i).add_mem (ha i) (hb i)
  smul_mem' c _ ha i := (f i).smul_mem c (ha i)

def boxesIso {ι : Type*} (f : ι → Submodule K E) :
    (boxes f) ≃ₗ[K] (∀ i, f i) where
  toFun x i := ⟨x.val i, x.property i⟩
  invFun y := ⟨fun i => (y i).val,fun i => (y i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma finrank_boxes {ι : Type*} [Fintype ι] (f : ι → Submodule K E)
    (h : ∀ i, finrank K (f i) = b) :
    finrank K (boxes f) = Fintype.card ι * b := by
  rw [(boxesIso f).finrank_eq,Module.finrank_pi_fintype]
  simp [h]

abbrev GroupOf (F V : Type*) [Field F] [AddCommGroup V] [Module F V] := V ≃ₗ[F] V

namespace Fit
variable (u : Fit F V d K E b)

def block (i : Node F V d) : Submodule K (GroupOf F V → E) :=
  boxes (fun g => u.piece (Node.move g i))

def localSpace (A : Frame F V) : Submodule K E :=
  ⨆ j : Node F V d, ⨆ _ : j.val.below A, u.piece j

def space (A : Frame F V) : Submodule K (GroupOf F V → E) :=
  boxes (fun g => u.localSpace (A.move g))

lemma space_mono {A B : Frame F V} (h : A.below B) :
    u.space A ≤ u.space B := by
  intro x hx g
  suffices he : u.localSpace (A.move g) ≤ u.localSpace (B.move g) from he (hx g)
  refine iSup_le (fun j => iSup_le fun hj => ?_)
  exact le_iSup_of_le j (le_iSup_of_le (Frame.below_trans hj (Frame.move_below g h)) le_rfl)

lemma block_le {i : Node F V d} {A : Frame F V} (h : i.val.below A) :
    u.block i ≤ u.space A := by
  intro x hx g
  suffices he : u.piece (Node.move g i) ≤ u.localSpace (A.move g) from he (hx g)
  exact le_iSup_of_le (Node.move g i) (le_iSup_of_le (Frame.move_below g h) le_rfl)

lemma block_disjoint {i : Node F V d} {A B : Frame F V}
    (h : i.val.below A) (r : A.cross B) : Disjoint (u.block i) (u.space B) := by
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  funext g
  apply Submodule.disjoint_def.mp (u.separate (Node.move g i)) (x g) (hx g)
  suffices he : u.localSpace (B.move g) ≤
      ⨆ j : Node F V d, ⨆ _ : (Node.move g i).val.cross j.val, u.piece j from he (hy g)
  refine iSup_le (fun j => iSup_le fun hj => ?_)
  exact le_iSup_of_le j
    (le_iSup_of_le (Frame.cross_below (Frame.move_below g h) hj (Frame.move_cross g r)) le_rfl)

variable [Fintype (GroupOf F V)]
lemma rank_block (i : Node F V d) :
    dim (u.block i) = (Fintype.card (GroupOf F V) : ℝ) * b := by
  unfold dim block
  rw [finrank_boxes _ (fun g => u.rank (Node.move g i)),Nat.cast_mul]

lemma upper (A : Frame F V) :
    dim (u.space A) ≤ (Fintype.card (GroupOf F V) : ℝ) * finrank K E := by
  have ht : finrank K (GroupOf F V → E) = Fintype.card (GroupOf F V) * finrank K E := by
    rw [Module.finrank_pi_fintype]
    simp
  unfold dim
  rw [← Nat.cast_mul, ← ht]
  exact Nat.cast_le.mpr (Submodule.finrank_le _)

end Fit
end Index
