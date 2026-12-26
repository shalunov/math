import MixedWorld
/-! Reading a local embedding on arbitrary vertex names. The finite
distance predicate quantifies over the actual named vertex set. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Internal
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P : Type u} [Preorder P] {J K : Type u} {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "V" => DeltaCount.Stage r
local notation "L" => (ordLabel r.ord)
local notation "M" => BooleanSimpleGraph B V
variable {c d : PosetRO P}


variable {x x' y y' z z' U U' D D' T T' E E' : Name (PosetRO P)}
variable {a b : PosetRO P}
theorem flipEq (h : a ≤ beq x y) : a ≤ beq y x := h.trans (beq_symm _ _).le
theorem same (a : B) (x : N) : a ≤ beq x x := le_top.trans (beq_refl _).ge
theorem chain (h : a ≤ beq x y) (k : a ≤ beq y z) : a ≤ beq x z :=
  (le_inf h k).trans (beq_trans _ _ _)
theorem transport (e : a ≤ beq x x') (t : a ≤ beq U U') (h : a ≤ mem x U) :
    a ≤ mem x' U' := by
  rw [beq_iff] at t
  exact (le_inf le_rfl ((le_inf e h).trans (mem_congr_item _ _ _))).trans
    (mem_congr_set (t.trans inf_le_left))
theorem casesOnJoin {ι : Type*} {v : ι → B} (h : a ≤ ⨆ i, v i)
    (step : ∀ (i : ι) (e : B), e ≤ a → e ≤ v i → e ≤ b) : a ≤ b := by
  apply (le_inf le_rfl h).trans
  rw [inf_iSup_eq]
  exact iSup_le fun i => step i _ inf_le_left inf_le_right

def walk (U D : N) : ℕ → N → N → B
  | 0, x, y => beq x y
  | n+1, x, y => walk U D n x y ⊔ ⨆ z : N,
      mem z U ⊓ mem (pair x z) D ⊓ walk U D n z y

theorem walk_sub (u : a ≤ beq U U') (d : a ≤ beq D D')
    (hx : a ≤ beq x x') (hy : a ≤ beq y y') (n : ℕ) (h : a ≤ walk U D n x y) :
    a ≤ walk U' D' n x' y' := by
  induction n generalizing a x x' with
  | zero => exact chain (flipEq hx) (chain h hy)
  | succ n ih =>
    rw [walk] at h
    rw [walk]
    apply (le_inf le_rfl h).trans
    rw [inf_sup_left,inf_iSup_eq]
    refine sup_le ((ih (inf_le_left.trans u) (inf_le_left.trans d)
      (inf_le_left.trans hx) (inf_le_left.trans hy) inf_le_right).trans le_sup_left) ?_
    refine iSup_le fun w => le_trans (le_iSup_of_le w ?_) le_sup_right
    exact le_inf (le_inf (transport (same _ _) (inf_le_left.trans u)
      (inf_le_right.trans (inf_le_left.trans inf_le_left)))
      (transport (pair_congr (inf_le_left.trans hx) (same _ _)) (inf_le_left.trans d)
      (inf_le_right.trans (inf_le_left.trans inf_le_right))))
      (ih (inf_le_left.trans u) (inf_le_left.trans d) (same _ _) (inf_le_left.trans hy)
        (inf_le_right.trans inf_le_right))

variable {X Y : Graph P r} {i j k l : DeltaCount.Stage r}

theorem Graph.edge (G : Graph P r) (hi : a ≤ G.pts.live i) (hj : a ≤ G.pts.live j) :
    a ≤ mem (pair (G.pts.val i) (G.pts.val j)) G.edges ↔ a ≤ G.mat.bit i j := by
  rw [G.read]
  exact ⟨fun h => le_inf (le_inf hi hj) h,fun h => h.trans inf_le_right⟩

theorem Graph.atMost (G : Graph P r) (hi : a ≤ G.pts.live i) (hj : a ≤ G.pts.live j) (n : ℕ) :
    a ≤ walk G.vertices G.edges n (G.pts.val i) (G.pts.val j) ↔
    a ≤ Wood.nearBy G.mat.bit n i j := by
  classical
  induction n generalizing a i with
  | zero =>
    rw [walk,Wood.nearBy]
    split
    next e => subst i; exact iff_of_true (same _ _) le_top
    next ne => exact ⟨fun h => (le_inf (le_inf hi hj) h).trans (G.pts.sep i j ne),
      fun h => h.trans bot_le⟩
  | succ n ih =>
    rw [walk,Wood.nearBy]
    constructor
    · intro h
      apply (le_inf le_rfl h).trans
      rw [inf_sup_left,inf_iSup_eq]
      refine sup_le (((ih (inf_le_left.trans hi) (inf_le_left.trans hj)).mp inf_le_right).trans
        le_sup_left) (iSup_le fun z => ?_)
      have sub : a ⊓ (mem z G.vertices ⊓ mem (pair (G.pts.val i) z) G.edges ⊓
          walk G.vertices G.edges n z (G.pts.val j)) ≤ G.zone ⊓ mem z G.vertices :=
        le_inf (inf_le_left.trans (hi.trans (G.pts.bound i)))
          (inf_le_right.trans (inf_le_left.trans inf_le_left))
      rw [G.pts.exactMem] at sub
      refine casesOnJoin sub fun k b hb ek => ?_
      have hk := ek.trans inf_le_left
      refine le_trans (le_iSup_of_le k (le_inf ?_ ?_)) le_sup_right
      · exact (G.edge (hb.trans (inf_le_left.trans hi)) hk).mp
          (transport (pair_congr (same _ _) (ek.trans inf_le_right)) (same _ _)
            (hb.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))))
      · exact (ih hk (hb.trans (inf_le_left.trans hj))).mp
          (walk_sub (same _ _) (same _ _) (ek.trans inf_le_right) (same _ _) _
            (hb.trans (inf_le_right.trans inf_le_right)))
    · intro h
      apply (le_inf le_rfl h).trans
      rw [inf_sup_left,inf_iSup_eq]
      refine sup_le (((ih (inf_le_left.trans hi) (inf_le_left.trans hj)).mpr inf_le_right).trans
        le_sup_left) (iSup_le fun k => ?_)
      have hk : a ⊓ (G.mat.bit i k ⊓ Wood.nearBy G.mat.bit n k j) ≤ G.pts.live k :=
        inf_le_right.trans (inf_le_left.trans (G.right i k))
      exact le_trans (le_iSup_of_le (G.pts.val k) (le_inf (le_inf
        (hk.trans (G.pts.member k))
        ((G.edge (inf_le_left.trans hi) hk).mpr (inf_le_right.trans inf_le_left)))
        ((ih hk (inf_le_left.trans hj)).mpr (inf_le_right.trans inf_le_right)))) le_sup_right

end MixedBV.Internal
end
