import IU4101LockRoster

open IU4101LimitCoordinateMatch IU4101MovedCoordinate IU4101RenderedObservation
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101ConeSupport IU4101LimitLocation IU4101FrozenAncestors IU4101PhysicalFreeze IU4101TypedGuardTests
open IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords IU4101DepthSort
open IU4101DemandCoordinates IU4101SortedDemandClosure IU4101ContinuationDenseLean
open IU4101SignedDemandRoster IU4101CoreRequestSequence IU4101SingleMatching
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101MatchingCertificate
open IU4101FreezeRoster IU4101ClosedPathFreeze IU4101FiniteTreeExtension IU4101FiniteBasis
open IU4101ClosedShapeCode IU4101SignedBasis IU4101Fusion IU4102.Native Classical
noncomputable section
namespace IU4101Lock
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 50000000
set_option maxRecDepth 17500

variable {P : RawPlan M} {L W U x y : M.obj} {w p q : N M}


theorem pinned_at (sh : ClosedShape P L W w) {r l : N M}
    (ar : active P r) (t : TargetUsed w (cp r l)) :
    ∃ k : N M, Meets w (cp r k) (cp r l) ∧ Pinned P w (rank P.I r) k.v l.v := by
  obtain ⟨a,m⟩ := t
  have e : lo a = r := by simpa only [SameRank,lo_cp] using sh.1.2.1 _ _ m
  have hit : Meets w (cp r (hi a)) (cp r l) := by
    rwa [← e,IU4101DenseMixed.pair_split,e]
  refine ⟨hi a,hit,active_mem ar,hi a,l,rfl,rfl,?_⟩
  rwa [rank_index_read ar]

theorem force_pair (act : TreeAction M.omega P.a L W U)
    (sh : ClosedShape P L W w) (com : Completes P.a P.I U w)
    (a : active P (lo p)) (r : lo p = lo q)
    (rel : IU4102.rel U (rank P.I (lo p)) (hi p).v (hi q).v) (used : TargetUsed w q) :
    Meets w p q := by
  obtain ⟨k,m⟩ := used
  have e : lo k = lo p := (show lo k = lo q from sh.1.2.1 _ _ m).trans r.symm
  have z := com _ _ m _ (active_mem a) (by rwa [e])
  have b := N.ext (act.distinct z rel)
  have eq : k = p := by
    calc
      k = cp (lo k) (hi k) := (IU4101DenseMixed.pair_split _).symm
      _ = p := by rw [e,b,IU4101DenseMixed.pair_split]
  exact eq ▸ m

theorem paired_rung (trees : AddressTrees M.omega P.a L W)
    (act : TreeAction M.omega P.a L W U)
    (sh : ClosedShape P L W w) (com : Completes P.a P.I U w)
    (hx : M.mem x P.X) (hy : M.mem y P.X) (move : MovedDiagram M.omega P.a L W U x y)
    {r k l d : N M} (ar : active P r) (li : IU4102.lim (rank P.I r))
    (link : Pinned P w (rank P.I r) k.v l.v)
    (used : TargetUsed w (slot P L W r (rawPath (rank P.I r) y l) d)) :
    Meets w (slot P L W r (rawPath (rank P.I r) x k) d)
      (slot P L W r (rawPath (rank P.I r) y l) d) := by
  obtain ⟨f,g,p,q,df,dg,fp,gq,cell⟩ := moved_entry_actual act hx hy move (link.moved com)
  have gx := (P.raw _).mp hx
  have gy := (P.raw _).mp hy
  have a : rawPath (rank P.I r) x k = p := by
    unfold rawPath
    rw [read_old gx.family df,read_old (gx.roster df) fp]
  have b : rawPath (rank P.I r) y l = q := by
    unfold rawPath
    rw [read_old gy.family dg,read_old (gy.roster dg) gq]
  have h : MovedPath M.omega L W U (rank P.I r) p q := by
    rcases cell with zz|⟨j,ji,_⟩|m
    · exact (li.1 zz.1).elim
    · exact (li.2 ⟨j,ji⟩).elim
    · exact m.2
  rw [a,b]
  rw [b] at used
  exact force_pair act sh com (active_slot trees ar li p d) (by simp only [slot,lo_cp])
    (slot_moves trees act ar li (IU4103.typed (gx.limit _ _ df li) fp).2 h d) used

theorem typed_proof (trees : AddressTrees M.omega P.a L W)
    (act : TreeAction M.omega P.a L W U)
    (sh : ClosedShape P L W w) (com : Completes P.a P.I U w)
    (hx : M.mem x P.X) (hy : M.mem y P.X) (move : MovedDiagram M.omega P.a L W U x y)
    {r l d : N M} {m : M.obj} {b : Bool} (ar : active P r)
    (t : TargetUsed w (cp r l))
    (u : TargetUsed w (secondary P L W y (cp r (cp l (cp d (asN M m))))))
    (bit : RawTest y (rank P.I r) l.v d.v m ↔ b = true) :
    CoordinateProof P L W x w (rank P.I r) l.v d.v m b := by
  obtain ⟨k,hit,pin⟩ := pinned_at sh ar t
  simp only [secondary,lo_cp,hi_cp] at u
  by_cases z : IU4102.void (rank P.I r)
  · exact .bottom z pin ((bottom_test_iff act hx hy move (pin.moved com) z).symm.trans bit)
  by_cases s : ∃ i, IU4102.succ i (rank P.I r)
  · rw [ite_eq_left s] at u
    obtain ⟨i,h⟩ := s
    obtain ⟨e,ai⟩ := before_rank_actual ar trees.height h
    obtain ⟨n,_,pn⟩ := pinned_at sh ai u
    rw [e] at pn
    exact .edge h pin pn ((successor_test_iff act hx hy move (pin.moved com) h (pn.moved com)).symm.trans bit)
  have li : IU4102.lim (rank P.I r) := ⟨z,s⟩
  rw [ite_eq_right s,ite_eq_left li] at u
  exact limit_proof_from_slots trees hx hy ar li hit (paired_rung trees act sh com hx hy move ar li pin u) bit

def Inspected (P : RawPlan M) (L W y : M.obj) (w j : N M) :=
  MayRead P j → TargetUsed w (primary (numeric P j)) ∧ TargetUsed w (secondary P L W y (numeric P j))

theorem inspected_atom (trees : AddressTrees M.omega P.a L W)
    (act : TreeAction M.omega P.a L W U)
    (sh : ClosedShape P L W w) (com : Completes P.a P.I U w)
    (hx : M.mem x P.X) (hy : M.mem y P.X) (move : MovedDiagram M.omega P.a L W U x y)
    {j : N M} {b : Bool} (used : Inspected P L W y w j)
    (hit : IU4102.row P.O j.v y ↔ b = true) :
    PinnedTest P L W x w j b := by
  by_cases found : ∃ i k n m, readCoord P j.v i k n m
  · obtain ⟨i,k,n,m,c⟩ := found
    by_cases valid : usable P i k n m
    · obtain ⟨a,g⟩ := used ⟨_,i,k,n,m,c,valid,rfl⟩
      rw [numeric_exact c valid] at a g
      let l : N M := ⟨k,valid.2.1⟩
      let d : N M := ⟨n,valid.2.2.1⟩
      have f : RawTest y i l.v d.v m ↔ b = true :=
        (show RawTest y i k n m ↔ IU4102.row P.O j.v y from
          ⟨fun h => (oldRow_test P c y).mpr ⟨hy,h⟩,fun h => ((oldRow_test P c y).mp h).2⟩).trans hit
      have acti := rank_index_actual (P:=P) valid.1
      have lk : asN M k = l := asN_v l
      have dn : asN M n = d := asN_v d
      simp only [packed,primary,lo_cp,hi_cp,lk,dn] at a g
      refine .inl (.inr ⟨i,k,n,m,c,?_⟩)
      have pr := typed_proof (m:=m) (b:=b) trees act sh com hx hy move acti.2 a g
      rw [acti.1] at pr
      exact pr f
    · have no := unusable_false hy c valid
      have f : b = false := by
        cases b
        · rfl
        · exact (no (hit.mpr rfl)).elim
      exact .inr ⟨f,i,k,n,m,c,valid⟩
  · exact .inl (.inl ⟨hit.mp ((oldRow_blank P j found y).mpr hy),found⟩)

end IU4101Lock
