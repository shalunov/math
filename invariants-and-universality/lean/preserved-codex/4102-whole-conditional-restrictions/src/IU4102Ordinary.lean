import IU4102Task
import IU4102RowRepairInsert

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
open IU4101PhysicalChildFiber IU4101FreeFreshMatch IU4101FreeSlotAction
variable (h : Batch M) (g : Start s)

theorem noScarcity (act : Actual s h D₀) (real' : g.Physical h d₀ d₁)
    (req : Demand g Y Z n₀ n₁ w v r l) :
    ¬ Scarce s.P s.L s.W g.D₀ Y n₀ w r l := by
  have hd := real'.2.2.split.prior.left
  have eq : g.D₀ = read M h.F d₀ := real'.1.trans (source_read s h act hd).symm
  have no : ¬ Gap s.P s.L s.W g.D₀ Y n₀ := eq.symm ▸ no_gap s h act hd req.yx
  exact fun bad => no ⟨_,_,_,req.stage.left,req.ar,req.fresh,req.parents,req.rungs,bad⟩

theorem ordinarySlot (act : Actual s h D₀) (real' : g.Physical h d₀ d₁)
    (req : Demand g Y Z n₀ n₁ w v r l) :
    ∃ m, FitsAt s.P s.L s.W g.D₀ Y n₀ w r m l ∧
      Shape s (appendPair w (cp r m) (cp r l)) := by
  have ok := noScarcity h g act real' req
  obtain ⟨R,T,pair,old,_⟩ := req.stage.done
  have shape := req.stage.left.1
  by_cases free : unaddressed s.P.a s.L (rank s.P.I r)
  · obtain ⟨m,fit⟩ := Classical.byContradiction
      (p:=∃ m, FitsAt s.P s.L s.W g.D₀ Y n₀ w r m l) fun no => ok (.inl ⟨free,no⟩)
    exact ⟨m,fit,(free_fresh_match req.ar free pair.1 shape old fit.fresh req.fresh).2.1⟩
  unfold unaddressed at free
  obtain ⟨u,b,ua,rel⟩ := Classical.byContradiction free
  have bw : M.mem b M.omega :=
    (s.trees.spaced.omegaSlots u ua (IU4103.typed s.trees.ladders.1 rel.choose_spec.1).1.2 b).mp ⟨_,rel⟩
  let j : N M := ⟨b,bw⟩
  obtain ⟨p,maps,choose⟩ := IU4101AddressedFreshMatch.addressed_fresh_match s.trees ua req.ar
    (d:=j) rel pair.1 shape old req.fresh req.parents
  have has : ∃ d, FitsAt s.P s.L s.W g.D₀ Y n₀ w r (slotNumber s.W (rank s.P.I r) p j d) l :=
    Classical.byContradiction fun no =>
      ok (.inr ⟨u,j,p,ua,rel,maps,fun z f => (choose z f).2.1,no⟩)
  obtain ⟨d,h⟩ := has
  exact ⟨_,h,(choose d h.fresh).2.1⟩

theorem sameOffRank (s : Setting M) {q : N M}
    (diff : rank s.P.I (lo q) ≠ rank s.P.I r) :
    TargetUsed (appendPair w (cp r m) (cp r l)) q ↔ TargetUsed w q := by
  refine ⟨?_,use_mono (append_pre _ _ _)⟩
  rintro ⟨u,hit⟩
  rcases (meets_append _ _ _ _ _).mp hit with h|⟨_,rfl⟩
  · exact ⟨u,h⟩
  exact (diff (by rw [lo_cp])).elim

theorem markOffRank (s : Setting M) (ia : M.mem i s.P.a) (diff : i ≠ rank s.P.I r) :
    Mark s (appendPair w (cp r m) (cp r l)) i n ↔ Mark s w i n :=
  sameOffRank s (by rw [lo_cp,(rank_index_actual ia).1]; exact diff)

theorem touchedOffRank (s : Setting M) (ia : M.mem i s.P.a) (diff : i ≠ rank s.P.I r) :
    Touched s (appendPair w (cp r m) (cp r l)) i a b ↔ Touched s w i a b :=
  exists_congr fun _ => and_congr (markOffRank s ia diff) Iff.rfl

theorem Layout.bookAbove (F : Layout s) (old : F.Booked w v) (ik : M.mem F.i (rank s.P.I r))
    (ar : active s.P r) : F.Booked (appendPair w (cp r m) (cp r l)) v := by
  have o := IU4103.ordMember s.trees.height (active_mem ar)
  have kr := o.1 _ ik _ (IU4103.succMem F.ki)
  have ne {x : M.obj} (xr : M.mem x (rank s.P.I r)) : x ≠ rank s.P.I r :=
    fun eq => IU4101.irref s.P.H _ (eq ▸ xr)
  exact ⟨fun q qk => (sameOffRank s (ne (o.1 _ kr _ qk))).trans (old.below _ qk),
    fun _ _ sh => (markOffRank s F.ka (ne kr)).trans (old.shared _ _ sh),
    fun ia _ _ sh => (touchedOffRank s ia (ne ik)).trans (old.classes ia _ _ sh)⟩

theorem insertHigh (act : Actual s h D₀) (real' : g.Physical h d₀ d₁)
    (req : Demand g Y Z n₀ n₁ w v r l) (above : M.mem g.layout.j (rank s.P.I r)) :
    Placed g Y Z n₀ n₁ w v r l := by
  obtain ⟨m,fit,shape⟩ := ordinarySlot h g act real' req
  obtain ⟨_,_,pair,c,d⟩ := req.stage.done
  have fin := Start.Paired.appendUpper g pair req.stage.left.1 req.stage.right.1
    c d req.ar above req.fresh shape
  have ir := (IU4103.ordMember s.trees.height (active_mem req.ar)).1
    _ above _ (IU4103.succMem g.layout.ij)
  exact ⟨_,_,append_pre _ _ _,reflPre _,⟨⟨shape,append_locks req.stage.left.2 fit⟩,
    req.stage.right,g.layout.bookAbove req.stage.booked ir req.ar,fin⟩,_,
    (meets_append _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)⟩

#print axioms insertHigh
end IU4102Physical
