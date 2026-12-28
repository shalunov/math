import IU4102ContinuingReady
import IU4102SaturateClosure
import IU4101RecordKeyFilter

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

open IU4101RecordKeyFilter

/-- Filter an arbitrary internal word by its target slots. -/
theorem retainedTargets (u : N M) (P : N M → Prop) (code : TestCode P) :
    ∃ b, ∀ p q, Meets b p q ↔ Meets u p q ∧ P q := by
  let pred := fun i => P (hi (look u i))
  have dp : TestCode pred := fun i => code ((Num.const u).look i).hi
  let L := positions pred (lo u)
  let f := fun i => look u (look L i)
  have inside : Inside f := graph_exists ((Num.const u).look ((Num.const L).look (Num.norm (V.root M))))
  refine ⟨tab (lo L) f,?_⟩
  intro p q
  unfold Meets
  rw [lo_tab]
  constructor
  · rintro ⟨i,lt,eq⟩
    obtain ⟨h,hp⟩ := (member_positions dp (lo u) _).mp ⟨_,lt,rfl⟩
    rw [look_tab inside lt] at eq
    change look u (look L i) = cp p q at eq
    refine ⟨⟨_,h,eq⟩,?_⟩
    change P (hi (look u (look L i))) at hp
    rwa [eq,hi_cp] at hp
  rintro ⟨⟨i,lt,eq⟩,hp⟩
  obtain ⟨j,hj,read⟩ := (member_positions dp (lo u) i).mpr
    ⟨lt,show P (hi (look u i)) from by rwa [eq,hi_cp]⟩
  refine ⟨_,hj,?_⟩
  rw [look_tab inside hj]
  change look u (look L j) = cp p q
  rw [show look L j = i from read,eq]

theorem Synchronized.initialHold (sync : Synchronized s k R T u₀ t)
    (one : Action s R) (su : Shape s u₀) (st : Shape s t)
    (old' : Holds s T v) (vt : WordSubset v t)
    (hit : Meets u₀ p q) (lt : M.mem (rank s.P.I (lo q)) k) (used : TargetUsed v q) :
    IU4102.rel R (rank s.P.I (lo q)) (hi p).v (hi q).v := by
  obtain ⟨p',old⟩ := used
  have ar := targetRead su hit
  have same : lo p' = lo q := st.1.2.1 _ _ (vt _ _ old)
  have mx := old' _ _ old _ (active_mem ar) (same.symm ▸ ar)
  obtain ⟨b,bx⟩ := one.ontoAt (active_mem ar) (hi q).ok
  let n : N M := ⟨b,(one.types bx).2.1⟩
  have eq := sync _ n (hi p') (hi q) _ lt bx mx
  have left : cp (lo q) (hi p') = p' :=
    (congrArg (fun r => cp r (hi p')) same.symm).trans (IU4101DenseMixed.pair_split p')
  rw [rank_index_read ar,left,IU4101DenseMixed.pair_split] at eq
  have known := eq.mpr (vt _ _ old)
  have id := (su.1.1 _ _ _ _ known hit).mpr rfl
  have h : n = hi p := (hi_cp _ _).symm.trans (congrArg hi id)
  rw [←h]
  exact bx

theorem Synchronized.balanceLeft (sync : Synchronized s k R T u₀ t)
    (ka : M.mem k s.P.a) (one : Action s R) (two : Action s T)
    (sh : Shape s w) (sv : Shape s v) (su : Shape s u₀) (st : Shape s t)
    (old : Holds s R w) (old' : Holds s T v)
    (wu : WordSubset w u₀) (vt : WordSubset v t) :
    ∃ b, Shape s b ∧ WordSubset w b ∧ WordSubset b u₀ ∧ Holds s R b ∧
      ∀ q, M.mem (rank s.P.I (lo q)) k → (TargetUsed b q ↔ TargetUsed w q ∨ TargetUsed v q) := by
  let P := fun q => TargetUsed w q ∨ (M.mem (rank s.P.I (lo q)) k ∧ TargetUsed v q)
  have code : TestCode P := fun q => (target_used_code (Num.const w) q).or
    (((rank_code (V.const s.P.I) q.lo).mem (V.const k)).and (target_used_code (Num.const v) q))
  obtain ⟨b,keep⟩ := retainedTargets u₀ P code
  have left : WordSubset w b := fun p q hit => (keep _ _).mpr ⟨wu p q hit,.inl ⟨_,hit⟩⟩
  have right : WordSubset b u₀ := fun p q hit => ((keep p q).mp hit).1
  have covers (q : N M) (lt : M.mem (rank s.P.I (lo q)) k) :
      TargetUsed b q ↔ TargetUsed w q ∨ TargetUsed v q := by
    constructor
    · rintro ⟨p,h⟩
      exact ((keep p q).mp h).2.imp_right And.right
    rintro (h|h)
    · exact left.used h
    obtain ⟨p,hp⟩ := sync.turn.transfer two one st lt (vt.used h)
    exact ⟨p,(keep _ _).mpr ⟨hp,.inr ⟨lt,h⟩⟩⟩
  refine ⟨b,shapeBySubset su right ?_,left,right,?_,covers⟩
  · intro p q hit i ia ip z za n h l ah zh desc
    obtain ⟨full,yes⟩ := (keep _ _).mp hit
    have same : rank s.P.I (lo q) = i := by
      rw [← show lo p = lo q from su.1.2.1 _ _ full]
      exact (active_read (P:=s.P) ip).1
    rw [←same] at desc
    rcases yes with used|⟨ik,used⟩
    · exact left.used (usedAncestor sh used za ah zh desc)
    have lt : M.mem (rank s.P.I (lo (cp h l))) k := by
      rw [lo_cp]
      obtain ⟨d,di,nd,_⟩ := desc
      rcases nd with eq|less
      · subst d
        exact (ladderRankUnique s.trees.ladders di zh) ▸ ik
      exact (IU4103.ordMember s.trees.height ka).1 _ ik _ (ladderStrict s.trees.ladders di zh less)
    exact (covers _ lt).mpr (.inr (usedAncestor sv used za ah zh desc))
  intro p q hit i ia ip
  obtain ⟨full,yes⟩ := (keep _ _).mp hit
  rcases yes with ⟨x,hx⟩|⟨lt,used⟩
  · have same := (su.1.1 _ _ _ _ (wu _ _ hx) full).mpr rfl
    exact old p q (same ▸ hx) i ia ip
  rw [←(active_read (P:=s.P) ip).1,show lo p = lo q from su.1.2.1 _ _ full]
  exact sync.initialHold one su st old' vt full lt used

#print axioms retainedTargets
#print axioms Synchronized.initialHold
#print axioms Synchronized.balanceLeft
end IU4102Physical
