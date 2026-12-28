import IU4102ContinuingStep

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

theorem Continuation.finishLeft (ad : IU4102.AD M.omega)
    (su : Shape s u₀) (st : Shape s t)
    (sync : Synchronized s g.layout.k g.A₀ g.A₁ u₀ t)
    (state : Continuation g u₀ t w v) (outer : g.layout.Outer w u₀) :
    ∃ w' v', Continuation g u₀ t w' v' ∧ WordSubset w w' ∧ WordSubset v v' ∧
      WordSubset u₀ w' := by
  let a := sorted s.P s.L u₀
  let F (j : N M) := j ≤ lo a → ∃ w' v', Continuation g u₀ t w' v' ∧
    WordSubset w w' ∧ WordSubset v v' ∧ WordSubset (take a j) w'
  have code : D (base M) (fun x => F (asN M x)) := by
    let j := Num.norm (V.root M)
    apply (j.le (Num.const (lo a))).imp
    apply D.exN
    apply D.exN
    let w' := (Num.norm (V.last (base M))).up
    let v' := Num.norm (V.last (base M).up)
    exact (continuationCode g u₀ t w' v').and ((wordSubsetCode (Num.const w) w').and
      ((wordSubsetCode (Num.const v) v').and
        (wordSubsetCode (take_code (Num.const a) j.up.up) w')))
  have proved : ∀ j : N M, F j := by
    intro j
    apply D.ind (r:=F) code _ _ j
    · intro _
      refine ⟨w,v,state,.refl _,.refl _,?_⟩
      intro p q pq
      obtain ⟨i,lt,_⟩ := (take_meets _ _ _ _).mp pq
      exact (lt0 _ lt).elim
    intro j ih cap
    have small := Sle.mp cap
    obtain ⟨b,c,cur,left,right,read⟩ := ih (le_of_lt small)
    let p := lo (look a j)
    let q := hi (look a j)
    have hit : Meets u₀ p q :=
      (sorted_meets s.P s.L u₀ p q).mp ⟨j,small,(IU4101DenseMixed.pair_split _).symm⟩
    have sub : WordSubset (take a (S j)) (appendPair (take a j) p q) :=
      fun _ _ => (take_step_meets _ _ _ _).mp
    have closed : TargetClosed s.P s.L s.W (appendPair (take a j) p q) := by
      intro x y h i ia ip z za n b l ab zb desc
      exact sub.used (early_closed s.trees su cap _ _ ((take_step_meets _ _ _ _).mpr h)
        i ia ip z za n b l ab zb desc)
    have next := shapeByStep su cur.left cur.wu hit read closed
    obtain ⟨_,_,more,old,old',add⟩ := cur.advance ad su st sync (outer.mono left) hit next
    refine ⟨_,_,more,left.trans old,right.trans old',?_⟩
    intro x y xy
    exact (read.trans old).add add _ _ ((take_step_meets _ _ _ _).mp xy)
  obtain ⟨_,_,end',left,right,did⟩ := proved (lo a) (.inl rfl)
  exact ⟨_,_,end',left,right,fun p q pq =>
    did p q ((take_meets _ _ _ _).mpr ((sorted_meets _ _ _ p q).mpr pq))⟩

/-- Both words may have arbitrary internal finite length. The first depth
pass carries common slots together. A second pass with the sides exchanged
finishes the independent rows while retaining every earlier match. -/
theorem Start.continueBoth (g : Start s) (ad : IU4102.AD M.omega)
    (pair : g.Paired R T) (old : Holds s R w) (old' : Holds s T v)
    (sh : Shape s w) (sv : Shape s v)
    (same : ∀ q : N M, M.mem (rank s.P.I (lo q)) g.layout.k → (TargetUsed w q ↔ TargetUsed v q))
    (su : Shape s u₀) (st : Shape s t) (wu : Pre w u₀) (vt : Pre v t)
    (new : g.layout.Outer w u₀) (new' : g.layout.Outer v t)
    (sync : Synchronized s g.layout.k R T u₀ t) : g.Done u₀ t := by
  have start : Continuation g u₀ t w v :=
    ⟨sh,sv,same,⟨R,T,pair,old,old'⟩,.ofPre wu,.ofPre vt⟩
  have first := sync.original pair
  obtain ⟨_,_,half,_,inc,left⟩ := start.finishLeft ad su st first new
  obtain ⟨_,_,both,_,inc',right⟩ := half.turn.finishLeft ad st su first.turn (new'.mono inc)
  obtain ⟨R',T',pair',a,b⟩ := both.turn.done
  exact ⟨R',T',pair',fun _ _ h => a _ _ (inc' _ _ (left _ _ h)),
    fun _ _ h => b _ _ (right _ _ h)⟩

#print axioms Continuation.finishLeft
#print axioms Start.continueBoth
end IU4102Physical
