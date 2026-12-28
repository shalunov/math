import IU4102PairedAction
import IU4102PatchRowsPrefix
import IU4101ChartLineage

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

open IU4101ActualAddressDepth

/-- Fixed pointwise on the target coordinates of a matching word. -/
def FixTargets (s : Setting M) (U : M.obj) (w : N M) :=
  ∀ (i : M.obj) (m : N M), M.mem i s.P.a → TargetUsed w (cp (rankIndex s.P i) m) →
    IU4102.rel U i m.v m.v

theorem FixTargets.atRank (fix : FixTargets s U w) (ar : active s.P r)
    (used : TargetUsed w (cp r m)) : IU4102.rel U (rank s.P.I r) m.v m.v := by
  apply fix _ _ (active_mem ar)
  rwa [rank_index_read ar]

theorem FixTargets.read (fix : FixTargets s U w) (sh : Shape s w) (used : TargetUsed w q) :
    IU4102.rel U (rank s.P.I (lo q)) (hi q).v (hi q).v := by
  obtain ⟨p,hp⟩ := used
  exact fix.atRank (targetRead sh hp) (by rw [IU4101DenseMixed.pair_split]; exact ⟨p,hp⟩)

theorem FixTargets.retain (sh : Shape s w) (fix : FixTargets s U w) (old : Holds s R w)
    (chain : ActionComposite R U T) : Holds s T w := by
  intro p q h i ia ip
  apply (chain i _ _).mpr
  refine ⟨_,old _ _ h i ia ip,fix _ _ ia ?_⟩
  have eq : rankIndex s.P i = lo p := rank_index_read ip
  have target : lo p = lo q := sh.1.2.1 _ _ h
  rw [eq,target,IU4101DenseMixed.pair_split]
  exact ⟨p,h⟩

theorem targetParent (sh : Shape s w) (ia : M.mem i s.P.a)
    (used : TargetUsed w (cp (rankIndex s.P i) m))
    (p : PhysicalParent M.omega s.P.a s.L s.W i m.v j n.v) :
    TargetUsed w (cp (rankIndex s.P j) n) ∧ depth s.P.a s.L j < depth s.P.a s.L i := by
  obtain ⟨u,ua,l,li,lj⟩ := IU4101Chart.depth_of_parent s p
  obtain ⟨q,hit⟩ := used
  have same : lo q = rankIndex s.P i := (sh.1.2.1 _ _ hit).trans (lo_cp _ _)
  have value : IU4102.val s.P.I i (lo q).v := by
    rw [same]
    have act := (rank_index_actual (P:=s.P) ia).2
    unfold active at act
    rwa [(rank_index_actual ia).1] at act
  have ja := s.trees.height.1 _ ia _ (s.trees.parentType p).1
  obtain ⟨eq,aj⟩ := rank_index_actual (P:=s.P) ja
  refine ⟨sh.2.1 q _ hit i ia value u ua l _ n aj (by rwa [eq]) ?_,?_⟩
  · rw [eq,hi_cp]
    exact physical_parent_is_ancestor s.trees ua rfl li lj p
  rw [depth_read s.trees ua lj,depth_read s.trees ua li]
  exact next _

/-- A least moved target would have all its physical ancestors fixed.
The induction is internal to the model, even for nonstandard depths. -/
theorem fixTargetsOfClosed (sh : Shape s w) (act : Action s U)
    (step : ∀ (i : M.obj) (m : N M) (y : M.obj), M.mem i s.P.a →
      TargetUsed w (cp (rankIndex s.P i) m) → IU4102.rel U i m.v y →
      Siblings M.omega s.P.a s.L s.W i m.v y → m.v = y) :
    FixTargets s U w := by
  let bad (d : N M) := ∃ (i : M.obj) (m : N M), M.mem i s.P.a ∧ depth s.P.a s.L i = d ∧
    TargetUsed w (cp (rankIndex s.P i) m) ∧ ¬ IU4102.rel U i m.v m.v
  have code : D (base M) (fun x => bad (asN M x)) := by
    apply D.ex
    apply D.exN
    let i := (V.last (base M)).up
    let m := Num.norm (V.last (base M).up)
    let d := (Num.norm (V.root M)).up.up
    exact (i.mem (V.const s.P.a)).and (((depth_code s.P.a s.L i).eq d).and
      ((target_used_code (Num.const w) ((rank_index_code s.P i).cp m)).and
        (rel_code' (V.const U) i m.v m.v).neg))
  intro i m ia used
  apply Classical.byContradiction
  intro no
  obtain ⟨d,⟨r,l,ra,hd,hit,fail⟩,first⟩ := Machine.least (P:=bad) code ⟨_,i,m,ia,rfl,used,no⟩
  obtain ⟨y,ly⟩ := act.defined ra l.ok
  have still : ParentsStill M.omega s.P.a s.L s.W U r l.v := by
    intro j x par
    let n : N M := ⟨x,(s.trees.parentType par).2.1⟩
    obtain ⟨h,lt⟩ := targetParent sh ra hit (n:=n) par
    have ja := s.trees.height.1 _ ra _ (s.trees.parentType par).1
    exact Classical.byContradiction fun non => first _ (hd ▸ lt) ⟨j,n,ja,rfl,h,non⟩
  have same := step r l y ra hit ly ((act.parentsStill s.P.H s.trees ly).mpr still)
  exact fail (same.symm ▸ ly)

theorem fixedDigit (s : Setting M)
    (sib : Siblings M.omega s.P.a s.L s.W i m.v y)
    (keep : ∀ d, FreeSlot s.P.a s.L s.W i m.v d → FreeSlot s.P.a s.L s.W i y d) : m.v = y := by
  obtain ⟨d,_,md⟩ := s.trees.digit (i:=i) m.ok
  exact s.trees.fibreUnique s.P.H sib md (keep d md)

/-- Outside the overridden rows, preserving the free digit suffices. -/
theorem fixTargetsOfDigits (sh : Shape s w) (act : Action s U)
    (keep : ∀ (i : M.obj) (m : N M) (y : M.obj), M.mem i s.P.a →
      TargetUsed w (cp (rankIndex s.P i) m) → IU4102.rel U i m.v y →
      ∀ d, FreeSlot s.P.a s.L s.W i m.v d → FreeSlot s.P.a s.L s.W i y d) :
    FixTargets s U w :=
  fixTargetsOfClosed sh act fun _ _ _ ia hit my sib => fixedDigit s sib (keep _ _ _ ia hit my)

#print axioms FixTargets.retain
#print axioms targetParent
#print axioms fixTargetsOfClosed
#print axioms fixTargetsOfDigits
end IU4102Physical
