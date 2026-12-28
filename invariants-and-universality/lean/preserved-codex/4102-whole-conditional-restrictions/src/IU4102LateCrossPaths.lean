import IU4102Meld
import IU4102JointCut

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
variable {s : Setting M} {R T A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ : M.obj}
variable {θ F₀ t' u' v' h' S' J D p f B : M.obj}
variable {n₀ n₁ w₀ w₁ : N M}
variable {l' m' b₀ b₁ : N M}

open IU4101WholeRosterCutoff IU4101SafeRungCutoff IU4101ExtractOldPaths
open IU4101FreezeRoster IU4101ContinuationSeparation IU4101LimitMarkerDigits IU4101PathCutoff
open IU4101LimitSlotBorel IU4101FreeSlotAction IU4101PathPrefixTransport IU4101CanonicalPaths
open IU4101RecordKeyFilter
variable {F : Layout s} {c r' a b d' : N M}

abbrev rungSlot (s : Setting M) (D : M.obj) (r m d : N M) :=
  slot s.P s.L s.W r (rawPath (rank s.P.I r) D m) d

def LimitInjective (s : Setting M) (D : M.obj) :=
  ∀ i, M.mem i s.P.a → IU4102.lim i → ∀ a b : N M, rawPath i D a = rawPath i D b → a = b

theorem preparedInjective {h : Batch M} {C : M.obj} (act : Actual s h C)
    (source : D₀ = prepared (bookOf s h) d₀) : LimitInjective s D₀ := by
  rw [source]
  intro i ia li
  exact (canonical_limit_paths (P:=s.P) (T:=s.T) (B:=s.B) (C:=s.C) (E:=s.E) (D:=d₀)
    act.raw h.table s.trees s.zero s.allocation ia li).2

theorem matchedTrace (D Y : M.obj) (mt : Meets w (cp r m) (cp r a))
    (li : IU4102.lim (rank s.P.I r)) :
    ∃ j, j < lo (chosen s.P w) ∧ ranked (ranks s.P w) j = r ∧
      read M (traces s.P D w false) j.v = rawPath (rank s.P.I r) D m ∧
      read M (traces s.P Y w true) j.v = rawPath (rank s.P.I r) Y a := by
  obtain ⟨i,iw,eq⟩ := mt
  have good : limitMatch s.P w i := by rwa [limitMatch,eq,lo_cp,lo_cp]
  obtain ⟨j,hj,e⟩ := (member_positions (limit_match_code s.P (Num.const w)) (lo w) i).mpr ⟨iw,good⟩
  have p : pairAt s.P w j = cp (cp r m) (cp r a) := (congrArg (look w) e).trans eq
  refine ⟨j,hj,?_⟩
  simp only [rank_reads s.P w hj,trace_reads s.P D w false hj,trace_reads s.P Y w true hj,
    p,lo_cp,hi_cp,ite_true,ite_false,Bool.false_eq_true,and_self]

theorem movedTrace (a₀ : Move s R D₀ Y₀) (sh : Shape s w) (hw : Holds s R w)
    (mt : Meets w (cp r m) (cp r a)) (li : IU4102.lim (rank s.P.I r)) :
    MovedPath M.omega s.L s.W R (rank s.P.I r)
      (rawPath (rank s.P.I r) D₀ m) (rawPath (rank s.P.I r) Y₀ a) := by
  obtain ⟨j,hj,rk,src,tgt⟩ := matchedTrace D₀ Y₀ mt li
  have rows := actual_old_paths a₀.per sh hw ((s.P.raw _).mpr a₀.source)
    ((s.P.raw _).mpr a₀.target) a₀.acts
  have moved := rows.moved j hj
  rwa [rk,src,tgt] at moved

theorem CutSide.targetSeparates (cu : CutSide F D₀ Y₀ w c)
    (inj : LimitInjective s D₀) (a₀ : Move s R D₀ Y₀) (sh : Shape s w) (hw : Holds s R w)
    (mt : Meets w (cp r m) (cp r a)) (mt' : Meets w (cp r m') (cp r b))
    (li : IU4102.lim (rank s.P.I r)) (atCut : rungSlot s Y₀ r a c = rungSlot s Y₀ r b c) : a = b := by
  obtain ⟨j,hj,rk,_,tgt⟩ := matchedTrace D₀ Y₀ mt li
  obtain ⟨l,hl,rk',_,tgt'⟩ := matchedTrace D₀ Y₀ mt' li
  have sep := cu.sep Y₀ true (.inr ⟨rfl,rfl⟩) j l c hj hl (IU823FO.refl c) (rk.trans rk'.symm)
  rw [rk,rk',tgt,tgt'] at sep
  have eq : rawPath (rank s.P.I r) Y₀ a = rawPath (rank s.P.I r) Y₀ b :=
    byContradiction fun ne => sep ne atCut
  have ar : active s.P r := by simpa only [lo_cp] using sh.2.2 _ _ mt
  have moved := movedTrace a₀ sh hw mt li
  rw [eq] at moved
  have maps := raw_limit_maps ((s.P.raw _).mpr a₀.source) ar li
  have mm := inj _ (active_mem ar) li m m' (moved_path_injective s.trees a₀.per ar li
    (maps m) (maps m') moved (movedTrace a₀ sh hw mt' li))
  exact (cp_inj ((sh.1.1 _ _ _ _ mt mt').mp (by rw [mm]))).2

#print axioms preparedInjective
#print axioms matchedTrace
#print axioms movedTrace
#print axioms CutSide.targetSeparates
end IU4102Physical
