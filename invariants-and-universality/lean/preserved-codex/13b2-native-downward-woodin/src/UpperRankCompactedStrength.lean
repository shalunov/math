import UpperRankCollapseElementary

set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

variable {M : ZFCModel.{0}} {κ H F U N old f collapse w : M.obj}
variable (h : Inaccessible M κ) (v : levels M κ H)
local notation "V" => rankModel h v

/-- An actual pre-collapse elementary factor at the requested source
level gives the whole original signed strength witness in Vκ once its
internal collapse is ranked and contains the specified old low envelope.
This is a single original strength witness, not an assertion that the
remaining pre-collapse Tarski–Vaught provider exists. -/
theorem actual_compacted_strength_witness
    {θ δ A c l : (V).obj}
    (θκ : M.mem θ.val κ) (ordθ : M.Ordinal θ.val)
    (δθ : M.mem δ.val θ.val) (lδ : M.mem l.val δ.val) (cl : M.mem c.val l.val)
    (LF : levels M θ.val F) (lw : M.mem l.val w) (wθ : M.mem w θ.val)
    (pre : Elementary M (M.app F θ.val) U f)
    (oldApp : ∀ x, M.mem x (M.app F θ.val) → M.app f x = M.app old x)
    (aθ : M.mem A.val (M.app F θ.val)) (cθ : M.mem c.val (M.app F θ.val))
    (low : M.sub (M.app F w) U)
    (cm : M.Map collapse U N) (co : M.Onto collapse U N) (ci : M.InjOn collapse U)
    (tn : M.isTrans N) (nr : M.mem N (M.app H κ))
    (iso : ∀ x y, M.mem x U → M.mem y U →
      (M.mem (M.app collapse x) (M.app collapse y) ↔ M.mem x y))
    (oldFixed : ∀ i, M.mem i c.val → M.app old i = i)
    (oldJump : M.mem l.val (M.app old c.val))
    (oldAgree : ∀ x, M.mem x (M.app F l.val) → (M.mem x A.val ↔ M.mem x (M.app old A.val))) :
    ∃ G Y e, levels V θ G ∧ (V).isTrans Y ∧
      Elementary V ((V).app G θ) Y e ∧
      (V).mem A ((V).app G θ) ∧ (V).mem c ((V).app G θ) ∧
      (∀ i, (V).mem i c → (V).app e i = i) ∧ (V).mem l ((V).app e c) ∧
      (V).sub ((V).app G l) Y ∧
      ∀ x, (V).mem x ((V).app G l) → ((V).mem x A ↔ (V).mem x ((V).app e A)) := by
  obtain ⟨j,el,comp⟩ := original_elementary_after_target_iso pre cm ci co iso
  have jw (x : M.obj) (hx : M.mem x (M.app F θ.val)) :
      M.app j x = M.app collapse (M.app old x) :=
    (comp _ hx).trans (congrArg (M.app collapse) (oldApp _ hx))
  have cov : M.sub (M.app F l.val) (M.app F w) := LF.mono ordθ (below_top wθ) lw
  have trw := LF.trans ordθ (below_top wθ)
  have fixedW := cutoff_collapse_fixes_transitive trw low cm co tn iso
  have lc : M.mem l.val (M.app F w) := LF.ordinals ordθ (below_top wθ) _ lw
  have lU := low _ lc
  have cU : M.mem (M.app old c.val) U := oldApp _ cθ ▸ (pre.1.2 _ cθ).1
  have aU : M.mem (M.app old A.val) U := oldApp _ aθ ▸ (pre.1.2 _ aθ).1
  refine actual_bounded_strength_witness h v θκ ordθ δθ lδ LF tn nr el aθ cθ ?_ ?_ ?_ ?_
  · intro i ic
    have iθ := LF.trans ordθ (at_top _ _) _ cθ _ ic
    have iw := (ord_mem ordθ wθ).1 _ lw _ ((ord_mem (ord_mem ordθ wθ) lw).1 _ cl _ ic)
    rw [jw _ iθ,oldFixed _ ic]
    exact fixedW _ (LF.ordinals ordθ (below_top wθ) _ iw)
  · rw [jw _ cθ,←fixedW _ lc]
    exact (iso _ _ lU cU).mpr oldJump
  · intro i il
    have iw := cov _ il
    have jx := (cm.2 _ (low _ iw)).1
    rwa [fixedW _ iw] at jx
  · intro x xl
    have xw := cov _ xl
    have xu := low _ xw
    rw [jw _ aθ]
    exact (oldAgree _ xl).trans (by simpa only [fixedW _ xw] using (iso _ _ xu aU).symm)

end IU13B2.Dyadic.InternalTree.Loom.RankSets
