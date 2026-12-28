import UpperRankCutoffTarget

set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

variable {M : ZFCModel.{0}} {B U Y p : M.obj}

/-- A real model-coded collapse fixes every point of an original
transitive subclass already contained in its domain. The least bad
point is found by the original model's Separation and Foundation. -/
theorem cutoff_collapse_fixes_transitive
    (small_tr : M.isTrans B) (sub : M.sub B U)
    (map : M.Map p U Y) (onto : M.Onto p U Y) (target_tr : M.isTrans Y)
    (iso : ∀ x y, M.mem x U → M.mem y U →
      (M.mem (M.app p x) (M.app p y) ↔ M.mem x y)) :
    ∀ x, M.mem x B → M.app p x = x := by
  classical
  obtain ⟨W,w⟩ := M.cut B (M.env p)
    (fun t => ∃ y, M.atPair (t 1) (t 0) y ∧ y ≠ t 0) (by sets16410)
  change ∀ x, M.mem x W ↔ M.mem x B ∧ ∃ y, M.atPair p x y ∧ y ≠ x at w
  have bad (x : M.obj) (xb : M.mem x B) (wrong : M.app p x ≠ x) : M.mem x W :=
    (w _).mpr ⟨xb,_,(map.2 _ (sub _ xb)).2,wrong⟩
  intro x xb
  apply Classical.byContradiction
  intro no
  obtain ⟨b,bw,min⟩ := M.laws.foundation W (nonempty_set (bad x xb no))
  obtain ⟨bb,y,yp,wrong⟩ := (w _).mp bw
  have bu := sub _ bb
  have fix (a : M.obj) (ab : M.mem a b) : M.app p a = a :=
    Classical.byContradiction (fun ar => min _ ab (bad _ (small_tr _ bb _ ab) ar))
  apply wrong
  rw [←map_at map yp]
  apply M.laws.ext
  intro a
  constructor
  · intro ap
    have ay := target_tr _ (map.2 _ bu).1 _ ap
    obtain ⟨c,cu,eq⟩ := onto _ ay
    have cb := (iso _ _ cu bu).mp (eq.symm ▸ ap)
    exact ((fix _ cb).symm.trans eq).symm ▸ cb
  · intro ab
    have au := sub _ (small_tr _ bb _ ab)
    exact fix _ ab ▸ (iso _ _ au bu).mpr ab

/-- The original signed agreement is not changed by collapsing the
actual factor target, provided the original low-rank envelope is in
the domain. The collapse does not supply that inclusion. -/
theorem cutoff_collapse_low_agreement {A Z : M.obj}
    (small_tr : M.isTrans B) (sub : M.sub B U)
    (map : M.Map p U Y) (onto : M.Onto p U Y) (target_tr : M.isTrans Y)
    (iso : ∀ x y, M.mem x U → M.mem y U →
      (M.mem (M.app p x) (M.app p y) ↔ M.mem x y))
    (z : M.mem Z U) (old : ∀ x, M.mem x B → (M.mem x A ↔ M.mem x Z)) :
    ∀ x, M.mem x B → (M.mem x A ↔ M.mem x (M.app p Z)) := by
  intro x xb
  have e := cutoff_collapse_fixes_transitive small_tr sub map onto target_tr iso x xb
  simpa only [e] using (old _ xb).trans (iso _ _ (sub _ xb) z).symm

end IU13B2.Dyadic.InternalTree.Loom.RankSets
