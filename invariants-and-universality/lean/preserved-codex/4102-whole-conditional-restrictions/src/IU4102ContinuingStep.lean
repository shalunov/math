import IU4102ContinuingShape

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
open IU4101OrderedTemporaryCompletion IU4101ActualAddressDepth IU4101ConeSupport
variable {s : Setting M} {g : Start s} {R T : M.obj}
variable {u₀ u₁ w₀ w₁ p q b m' : N M}

theorem Continuation.extendSlot (ad : IU4102.AD M.omega)
    (su : Shape s u₀) (st : Shape s t)
    (sync : Synchronized s g.layout.k g.A₀ g.A₁ u₀ t)
    (state : Continuation g u₀ t w v) (outer : g.layout.Outer w u₀)
    (hit : Meets u₀ (cp r m) (cp r l))
    (sh : Shape s (appendPair w (cp r m) (cp r l))) :
    ∃ w' v', Continuation g u₀ t w' v' ∧ WordSubset w w' ∧ WordSubset v v' ∧
      Meets w' (cp r m) (cp r l) := by
  by_cases used : TargetUsed w (cp r l)
  · obtain ⟨p,hp⟩ := used
    have eq := (su.1.1 _ _ _ _ (state.wu _ _ hp) hit).mpr rfl
    exact ⟨w,v,state,.refl _,.refl _,eq ▸ hp⟩
  have ar : active s.P r := by simpa only [lo_cp] using su.2.2 _ _ hit
  have lt := (outer _ _ hit).resolve_left (fun h => used ⟨_,h⟩)
  rw [lo_cp] at lt
  have pre := WordSubset.ofPre (append_pre w (cp r m) (cp r l))
  have next : Meets (appendPair w (cp r m) (cp r l)) (cp r m) (cp r l) :=
    (meets_append _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)
  obtain ⟨R,T,pair,old,old'⟩ := state.done
  rcases lt with low|high
  · obtain ⟨x,mx⟩ := g.left.per.defined (active_mem ar) m.ok
    obtain ⟨y,yx⟩ := g.right.per.ontoAt (active_mem ar) (g.left.per.types mx).2.2
    let n : N M := ⟨y,(g.right.per.types yx).2.1⟩
    have nx : IU4102.rel g.A₁ (rank s.P.I r) n.v x := yx
    have iff' := sync _ m n l x low mx nx
    rw [rank_index_read ar] at iff'
    have target := iff'.mp hit
    have right := sameLowerShape g.layout.ka low st state.right state.vt target sh state.same
    have done := Start.Paired.appendLower g (m':=n) ad pair state.left state.right old old'
      state.same ar low used sh mx nx
    exact ⟨_,_,⟨sh,right,state.same.both _ _ _,done,state.wu.add hit,state.vt.add target⟩,
      pre,WordSubset.ofPre (append_pre _ _ _),next⟩
  have done := Start.Paired.appendUpper g pair state.left state.right old old' ar high used sh
  exact ⟨_,_,⟨sh,state.right,state.same.upper (F:=g.layout) ar high m l,done,
    state.wu.add hit,state.vt⟩,pre,.refl _,next⟩

theorem Continuation.advance (ad : IU4102.AD M.omega)
    (su : Shape s u₀) (st : Shape s t)
    (sync : Synchronized s g.layout.k g.A₀ g.A₁ u₀ t)
    (state : Continuation g u₀ t w v) (outer : g.layout.Outer w u₀)
    (hit : Meets u₀ p q) (sh : Shape s (appendPair w p q)) :
    ∃ w' v', Continuation g u₀ t w' v' ∧ WordSubset w w' ∧ WordSubset v v' ∧
      Meets w' p q := by
  have ep : cp (lo p) (hi p) = p := IU4101DenseMixed.pair_split p
  have eq : cp (lo p) (hi q) = q :=
    (congrArg (fun r => cp r (hi q)) (su.1.2.1 _ _ hit)).trans (IU4101DenseMixed.pair_split q)
  obtain ⟨w',v',state',p',q',hit'⟩ := state.extendSlot (r:=lo p) (m:=hi p) (l:=hi q)
    ad su st sync outer (by rwa [ep,eq]) (by rwa [ep,eq])
  exact ⟨_,_,state',p',q',by rwa [ep,eq] at hit'⟩

#print axioms Continuation.extendSlot
#print axioms Continuation.advance
end IU4102Physical
