import IU4102SaturateClosure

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
variable {s : Setting M} {T R S' f g h : M.obj} {a b p q : N M}
variable {w' v' : N M}
variable (F : Layout s)

/-- Reading the origin of an actual slot gives exactly the three allowed
new cases. No later rank acquires a new target. -/
theorem Layout.originMark (origin : F.Origin w v w') (ia : M.mem i s.P.a)
    (used : Mark s w' i m) :
    Mark s w i m ∨ (M.mem i F.k ∧ Mark s v i m) ∨
      (i = F.k ∧ ∃ n, Mark s v i n ∧ SharedIndex F.c₀ F.c₁ m.v n.v) ∨
      (i = F.i ∧ ∃ n, Mark s v i n ∧ MemberPair F.p₀ F.p₁ F.q₀ F.q₁ m.v n.v) := by
  rcases origin _ used with old|⟨t,hit,eq,link⟩
  · exact .inl old
  rw [lo_cp] at eq
  rw [lo_cp,hi_cp,(rank_index_actual ia).1] at link
  have mv : Mark s v i (hi t) := by unfold Mark; rwa [eq,IU4101DenseMixed.pair_split]
  rcases link with ⟨low,same⟩|⟨ki,shared⟩|⟨ii,members⟩
  · exact .inr (.inl ⟨low,same.symm ▸ mv⟩)
  · exact .inr (.inr (.inl ⟨ki,_,mv,shared⟩))
  exact .inr (.inr (.inr ⟨ii,_,mv,members⟩))

/-- Sweep each of the two original lists once. The independent physical
actions stay fixed and every additional target is linked to a target
already present in the opposite original word. -/
theorem Layout.saturate (one : Action s R) (two : Action s T)
    (sh : Shape s w) (sv : Shape s v) (hw : Holds s R w) (hv : Holds s T v) :
    ∃ w' v', Pre w w' ∧ Pre v v' ∧ Shape s w' ∧ Shape s v' ∧
      Holds s R w' ∧ Holds s T v' ∧ F.Booked w' v' ∧ F.Origin w v w' ∧ F.turn.Origin v w v' := by
  obtain ⟨u,pu,su,hu,ou,left⟩ := F.sweepClosed one sh sv hw
  obtain ⟨t,pt,st,ht,ot,right⟩ := F.turn.sweepClosed two sv sh hv
  exact ⟨u,t,pu,pt,su,st,hu,ht,
    F.servedBooked (F.extendService left pu ot) (F.turn.extendService right pt ou),ou,ot⟩

#print axioms Layout.originMark
#print axioms Layout.saturate
end IU4102Physical
