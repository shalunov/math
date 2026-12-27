import DouchaSweepPreservation16410
import InternalCentralKill16410

/-! Invariant membership and exact per-row cut tests for one
transfer on a previously multipliable tape. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 38000000
set_option maxRecDepth 14000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

structure LiteralInclusion (F U : GroupCode M) (f : M.obj) : Prop where
  embed : Embedding F U f
  read : ∀ t, M.mem t F.carrier → M.app f t = t

theorem LiteralInclusion.sub {F U : GroupCode M} {f : M.obj} (I : LiteralInclusion F U f) :
    M.sub F.carrier U.carrier := fun _ h => I.read _ h ▸ ((I.embed.1.1.2 _ h).1)

theorem LiteralInclusion.mul {F U : GroupCode M} {f x y : M.obj} (I : LiteralInclusion F U f)
    (hx : M.mem x F.carrier) (hy : M.mem y F.carrier) : F.prod x y = U.prod x y := by
  simpa only [I.read _ (product_mem F hx hy),I.read _ hx,I.read _ hy] using I.embed.1.2.2 _ _ hx hy

theorem LiteralInclusion.inv {F U : GroupCode M} {f x : M.obj} (I : LiteralInclusion F U f)
    (hx : M.mem x F.carrier) : F.inverse x = U.inverse x := by
  simpa only [I.read _ (inverse_mem F hx),I.read _ hx] using
    IU16410.CentralPool.hom_preserves_inverse I.embed.1 hx

theorem LiteralInclusion.mul_mem {F U : GroupCode M} {f x y : M.obj} (I : LiteralInclusion F U f)
    (hx : M.mem x F.carrier) (hy : M.mem y F.carrier) : M.mem (U.prod x y) F.carrier :=
  I.mul hx hy ▸ product_mem F hx hy

theorem LiteralInclusion.inv_mem {F U : GroupCode M} {f x : M.obj} (I : LiteralInclusion F U f)
    (hx : M.mem x F.carrier) : M.mem (U.inverse x) F.carrier :=
  I.inv hx ▸ inverse_mem F hx

/-- Both base multiplications reflect as well as preserve membership
in any of the actual subgroups sharing the transferred base value. -/
theorem transfer_membership {F U : GroupCode M} {f a x : M.obj}
    (I : LiteralInclusion F U f) (ha : M.mem a F.carrier) (xu : M.mem x U.carrier) :
    (M.mem (U.prod x (U.inverse a)) F.carrier ↔ M.mem x F.carrier) ∧
    (M.mem (U.prod a x) F.carrier ↔ M.mem x F.carrier) := by
  have inv := I.inv_mem ha
  have au := I.sub _ ha
  have ai := I.sub _ inv
  refine ⟨⟨?_,fun hx => I.mul_mem hx inv⟩,⟨?_,fun hx => I.mul_mem ha hx⟩⟩
  · intro hx
    have A : U.prod (U.prod x (U.inverse a)) a = U.prod x (U.prod (U.inverse a) a) :=
      U.assoc _ _ _ xu ai au
    have e := A.trans ((congrArg (U.prod x) (U.inv_law _ au).1).trans (U.unit_law _ xu).2)
    exact e ▸ I.mul_mem hx ha
  · intro hx
    have A : U.prod (U.inverse a) (U.prod a x) = U.prod (U.prod (U.inverse a) a) x :=
      (U.assoc _ _ _ ai au xu).symm
    have e := A.trans ((congrArg (fun w => U.prod w x) (U.inv_law _ au).1).trans (U.unit_law _ xu).1)
    exact e ▸ I.mul_mem inv hx

theorem patch_word_membership {F U : GroupCode M} {f n i a w p w' p' k : M.obj}
    (I : LiteralInclusion F U f) (ha : M.mem a F.carrier)
    (W : M.Map w n U.carrier) (P : RightWordPatch M U n i a w p w' p')
    (kn : M.mem k n) : M.mem (M.app w' k) F.carrier ↔ M.mem (M.app w k) F.carrier := by
  classical
  by_cases same : k = i
  · subst k
    rw [P.rowHere]
    exact (transfer_membership I ha (W.2 _ kn).1).1
  · by_cases next : k = M.succ i
    · subst k
      rw [P.rowAfter]
      exact (transfer_membership I ha (W.2 _ kn).1).2
    · rw [P.rest _ kn same next]

/-- The selected old side and the exact old radius code can be used
again, not just a new existential mixed-row witness. -/
theorem patch_same_factor_cut {F U : GroupCode M} {f d n i a l r p q l' r' p' q' k code : M.obj}
    (I : LiteralInclusion F U f) (D : MetricCuts F d) (ha : M.mem a F.carrier)
    (L : M.Map l n U.carrier) (R : M.Map r n U.carrier)
    (LP : RightWordPatch M U n i a l p l' p') (RP : RightWordPatch M U n i a r q r' q')
    (kn : M.mem k n)
    (old : SameFactorCut M F d (M.app l k) (M.app r k) code) :
    SameFactorCut M F d (M.app l' k) (M.app r' k) code := by
  classical
  obtain ⟨radius,eq,hx,hy,hit⟩ := old
  refine ⟨radius,eq,(patch_word_membership I ha L LP kn).mpr hx,
    (patch_word_membership I ha R RP kn).mpr hy,?_⟩
  by_cases same : k = i
  · subst k
    rw [LP.rowHere,RP.rowHere]
    exact (designated_cut_iff I.embed I.read D ha hx hy radius).1.mp hit
  · by_cases next : k = M.succ i
    · subst k
      rw [LP.rowAfter,RP.rowAfter]
      exact (designated_cut_iff I.embed I.read D ha hx hy radius).2.mp hit
    · rwa [LP.rest _ kn same next,RP.rest _ kn same next]

def MultipliableTape (M : ZFCModel.{0}) (L R : GroupCode M) (d e n l r costs : M.obj) : Prop :=
  ∀ i, M.mem i n →
    SameFactorCut M L d (M.app l i) (M.app r i) (M.app costs i) ∨
    SameFactorCut M R e (M.app l i) (M.app r i) (M.app costs i)

theorem patch_multipliable_tape {L R U : GroupCode M} {f g d e n i a l r p q l' r' p' q' costs : M.obj}
    (IL : LiteralInclusion L U f) (IR : LiteralInclusion R U g)
    (DL : MetricCuts L d) (DR : MetricCuts R e) (aL : M.mem a L.carrier) (aR : M.mem a R.carrier)
    (WL : M.Map l n U.carrier) (WR : M.Map r n U.carrier)
    (LP : RightWordPatch M U n i a l p l' p') (RP : RightWordPatch M U n i a r q r' q')
    (tape : MultipliableTape M L R d e n l r costs) :
    MultipliableTape M L R d e n l' r' costs :=
  fun i ih => (tape i ih).imp (patch_same_factor_cut IL DL aL WL WR LP RP ih)
    (patch_same_factor_cut IR DR aR WL WR LP RP ih)

end IU16410.DouchaMixed

