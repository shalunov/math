import IU4102SplitTransfer

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101FiniteBasis IU4101SignedBasis IU4101SingleMatching
open IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101MatchingCertificate
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension IU4101ClosedShapeCode
open IU4101NumericBorel IU4101CoreRequestSequence IU4101SignedDemandRoster IU4101SortedDemandClosure IU4101Fusion IU4101Lock IU4102.Native Classical
noncomputable section
namespace IU4102Physical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
open IU4101LimitActualPath IU4101FrozenAncestors IU4101ClosedPathFreeze IU4101ContinuationDenseLean
open IU4101PhysicalFreeze IU4101TwoSortStage IU4101LimitLocation
open IU4102PreparedSplit IU4101CanonicalRawPoint IU4101Chart IU4101LookupPoolAlignment
variable {s : Setting M} {R T a b A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ : M.obj}
variable {θ F₀ t' u' v' h' S' J D p f B : M.obj}
variable {n₀ n₁ w₀ w₁ : N M}
variable {l' m' b₀ b₁ : N M}


theorem splitImageFresh (sh : Shape s w) (act : Action s R) (hw : Holds s R w)
    (ar : active s.P r) (ma : IU4102.rel R (rank s.P.I r) m.v b₀.v) :
    (¬ SourceUsed w (cp r m)) ↔ ¬ TargetUsed w (cp r b₀) := by
  constructor
  · rintro free ⟨p,pb⟩
    have eq := (sh.1.2.1 _ _ pb).trans (lo_cp _ _)
    have rel := splitHold sh hw pb (congrArg (rank s.P.I) eq)
    rw [hi_cp] at rel
    have ep : p = cp r m := (IU4101DenseMixed.pair_split p).symm.trans (by
      rw [eq,show hi p = m from N.ext (act.distinct rel ma)])
    exact free ⟨_,ep ▸ pb⟩
  rintro free ⟨p,mp⟩
  have eq := (sh.1.2.1 _ _ mp).symm.trans (lo_cp _ _)
  have rel := hw _ _ mp _ (active_mem ar) (by rw [lo_cp]; exact ar)
  rw [hi_cp] at rel
  have ep : p = cp r b₀ := (IU4101DenseMixed.pair_split p).symm.trans (by
    rw [eq,show hi p = b₀ from N.ext (act.single rel ma)])
  exact free ⟨_,ep ▸ mp⟩

theorem splitSiblingImage (sh : Shape s w) (act : Action s R) (hw : Holds s R w)
    (ar : active s.P r) (fresh : ¬ TargetUsed w (cp r l))
    (anchor : Shape s (appendPair w (cp r b₁) (cp r l)))
    (sib : Siblings M.omega s.P.a s.L s.W (rank s.P.I r) b₁.v m.v)
    (new : ¬ SourceUsed w (cp r m)) :
    ∃ a : N M, IU4102.rel R (rank s.P.I r) m.v a.v ∧ ¬ TargetUsed w (cp r a) ∧
      Siblings M.omega s.P.a s.L s.W (rank s.P.I r) a.v l.v := by
  obtain ⟨b,ab,_,bl⟩ := repairSlot act hw ar anchor fresh
  obtain ⟨x,mx⟩ := act.defined (active_mem ar) m.ok
  let y : N M := ⟨x,(act.types mx).2.2⟩
  exact ⟨y,mx,(splitImageFresh sh act hw ar mx).mp new,
    ((act.siblingsIff s.P.H s.trees ab mx).mp sib).symm.trans bl⟩

#print axioms splitImageFresh
#print axioms splitSiblingImage
end IU4102Physical
