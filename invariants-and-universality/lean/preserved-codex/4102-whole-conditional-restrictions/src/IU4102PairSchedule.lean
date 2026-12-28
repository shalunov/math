import IU4102Sweep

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
variable {s : Setting M} {n₀ n₁ b : N M}
variable (g : Start s)
variable (hy : M.mem Y s.P.X)
variable (insert : g.CanInsert Y Z n₀ n₁)
include hy insert

theorem Start.prefill (init : g.Ready Y Z n₀ n₁ w v)
    (ar : active s.P r) (li : IU4102.lim (rank s.P.I r)) (l : N M) :
    ∃ u t, Pre w u ∧ Pre v t ∧ g.Ready Y Z n₀ n₁ u t ∧ Rungs s.P s.L s.W Y n₀ u r l := by
  let path := rawPath (rank s.P.I r) Y l
  let f := slot s.P s.L s.W r path
  have df : MapCode f := fun dj => slot_code s.P s.L s.W (Num.const r) (V.const path) dj
  suffices ∃ u t, Pre w u ∧ Pre v t ∧ g.Ready Y Z n₀ n₁ u t ∧ Visited f u n₀ by
    obtain ⟨u,t,a,b,h,all⟩ := this
    exact ⟨u,t,a,b,h,fun _ => all⟩
  apply sweepWords (P:=g.Ready Y Z n₀ n₁) (g.readyCode _ _ _ _) df init
  intro d u t _ _ _ cl seen fresh
  have act := active_slot s.trees ar li path d
  have pred := (rung_predecessor s.trees s.zero s.allocation ar li d).2
  have par : IU4101AddressedFreshMatch.Covered s.P s.L s.W u (lo (f d)) (hi (f d)) := by
    intro z za a h b ah rH ds
    obtain ⟨ad,eq⟩ := target_ancestor_slot s.trees ar li (raw_limit_maps hy ar li l) d za ah rH ds
    rcases ad with rfl|ad
    · exact .inl (eq.symm.trans (IU4101DenseMixed.pair_split (f a)).symm)
    exact .inr (eq ▸ seen a ad)
  have rs : Rungs s.P s.L s.W Y n₀ u (lo (f d)) (hi (f d)) := by
    intro lim
    simp only [f,slot,lo_cp] at lim
    exact (lim.2 ⟨_,pred⟩).elim
  rw [← IU4101DenseMixed.pair_split (f d)] at fresh ⊢
  exact insert _ _ _ _ cl act fresh par rs

theorem Start.place (init : g.Ready Y Z n₀ n₁ w v)
    (ar : active s.P r) (fresh : ¬ TargetUsed w (cp r l))
    (parents : IU4101AddressedFreshMatch.Covered s.P s.L s.W w r l) :
    ∃ u t, Pre w u ∧ Pre v t ∧ g.Ready Y Z n₀ n₁ u t ∧ TargetUsed u (cp r l) := by
  by_cases li : IU4102.lim (rank s.P.I r)
  · obtain ⟨u,t,p,q,cl,rs⟩ := g.prefill hy insert init ar li l
    by_cases used : TargetUsed u (cp r l)
    · exact ⟨u,t,p,q,cl,used⟩
    have par : IU4101AddressedFreshMatch.Covered s.P s.L s.W u r l :=
      fun t a d h b ah ir dc => (parents t a d h b ah ir dc).imp_right (use_mono p)
    obtain ⟨a,b,pa,qb,ready,hit⟩ := insert _ _ _ _ cl ar used par rs
    exact ⟨a,b,structural_prefix_trans p pa,structural_prefix_trans q qb,ready,hit⟩
  exact insert _ _ _ _ init ar fresh parents (fun h => (li h).elim)

theorem Start.schedule (init : g.Ready Y Z n₀ n₁ w v) (c : N M) :
    ∃ x y, Pre w x ∧ Pre v y ∧ g.Ready Y Z n₀ n₁ x y ∧ Seen s Y c x := by
  let a := scheduled s.P s.L s.W Y c
  have df : MapCode (look a) := fun d => (Num.const a).look d
  obtain ⟨_,activeList,order⟩ := actual_guard_schedule (y:=Y) s.trees s.trees.height c
  apply sweepWords (P:=g.Ready Y Z n₀ n₁) (g.readyCode _ _ _ _) df init
  intro i u t il _ _ stage seen fresh
  have par : IU4101AddressedFreshMatch.Covered s.P s.L s.W u (lo (look a i)) (hi (look a i)) := by
    intro z za d h b ah rH ds
    rcases order i il z za d h b ah rH ds with eq|⟨j,ji,eq⟩
    · exact .inl (eq.symm.trans (IU4101DenseMixed.pair_split (look a i)).symm)
    exact .inr (eq ▸ seen j ji)
  rw [← IU4101DenseMixed.pair_split (look a i)] at fresh ⊢
  exact g.place hy insert stage (activeList i il) fresh par

#print axioms Start.schedule
end IU4102Physical
