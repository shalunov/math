import IU4101FreezeRoster
import IU4101TemporaryTreeCompletion
import IU4101PhysicalChildFiber

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101PhysicalFreeze IU4101FrozenAncestors IU4101FreezeRoster IU4101ActualRankQueries
open IU4101SubtreeWordSwap IU4101PhysicalConeAction IU4101ConeSupport IU4101LimitLocation
open IU4101SingleMatching IU4101SingleTreeDock IU4101FiniteTreeExtension IU4101TemporaryTreeCompletion
open IU4101OrderedNumericWords IU4102.Native Classical
noncomputable section
namespace IU4101ClosedPathFreeze
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 105000000
set_option maxRecDepth 21000

theorem omega_initial {p : M.obj} (H : IU4102.ZF M.obj)
    (g : IU4103.maps p M.omega M.omega) (n : N M) :
    IU4103.maps (initial p n) n.v M.omega ∧
      IU4103.past p n.v (initial p n) ∧
      ∀ i : N M, i < n → read M (initial p n) i.v = read M p i.v := by
  have typed : ∀ i, M.mem i n.v → M.mem i M.omega := fun i hi => IU311Internal.bounded_nat n i hi
  obtain ⟨gg,ev⟩ := built_graph n.v (P:=IU4102.el M.omega) ((V.const p).rd (V.root M))
    (fun i hi => (IU4103.typed g (legal_read_old g (typed i hi))).2)
  obtain ⟨q,pq⟩ := IU4103.pastExists H p n.v
  have gp := IU4103.pastMaps g typed pq
  have same : initial p n = q := by
    apply IU4101TargetRows.old_graph_eq_read H gg gp
    intro i hi
    rw [read_old gg ((ev i _).mpr ⟨hi,rfl⟩)]
    exact read_old g (IU4103.valSub (IU4103.pastSub pq) (legal_read_old gp hi))
  exact ⟨gg,same.symm ▸ pq,fun i hi => read_old gg ((ev i.v _).mpr ⟨hi,rfl⟩)⟩

theorem nested_omega_initial {p : M.obj} (H : IU4102.ZF M.obj)
    (g : IU4103.maps p M.omega M.omega) {m n : N M} (nm : n ≤ m) :
    initial (initial p m) n = initial p n := by
  obtain ⟨gm,_,mr⟩ := omega_initial H g m
  obtain ⟨gn,nn⟩ := initial_read gm nm
  obtain ⟨gn',_,nr⟩ := omega_initial H g n
  apply IU4101TargetRows.old_graph_eq_read H gn gn'
  intro i ii
  let j : N M := ⟨i,IU311Internal.bounded_nat n i ii⟩
  exact (nn j ii).trans ((mr j (tll ii nm)).trans (nr j ii).symm)

theorem slot_word_initial {P : RawPlan M} {L W q : M.obj} (trees : AddressTrees M.omega P.a L W)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r))
    (maps : IU4103.maps q M.omega M.omega) (d : N M) :
    let c := slot P L W r q d
    slotWord W (rank P.I (lo c)) (hi c) = initial q (S d) := by
  let c := slot P L W r q d
  obtain ⟨x,F,rr,⟨v,_,sv,past⟩,rf,fx⟩ := slot_locates trees ar lr maps d
  change IU4102.rel L (rank P.I r) d.v (rank P.I (lo c)) at rr
  have sx : v = (S d).v := IU4103.succEq P.H sv (original_succ d)
  have pa : IU4103.past q (S d).v x := sx ▸ past
  have e := IU4103.pastUnique P.H pa (omega_initial P.H maps (S d)).2.1
  obtain ⟨G,rg,g,_,inj⟩ := trees.words.slots (rank P.I r) d.v (rank P.I (lo c)) (S d).v
    (active_mem ar) rr (original_succ d)
  have wc := (slot_word_read trees (active_mem ar) rr (hi c)).2
  have same := trees.words.distinct _ _ _ rf rg
  have rb := word_bank_read trees.words rg
  change IU4102.val F x (hi c).v at fx
  rw [same] at fx
  rw [rb] at wc
  exact (inj _ _ _ wc fx).trans e

theorem target_ancestor_slot {P : RawPlan M} {L W q u : M.obj}
    (trees : AddressTrees M.omega P.a L W)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r))
    (maps : IU4103.maps q M.omega M.omega) (d : N M)
    (ua : M.mem u P.a) {n h b : N M} (ah : active P h)
    (nh : IU4102.rel L u n.v (rank P.I h))
    (desc : DescendsThrough L W u (rank P.I h) n b
      (rank P.I (lo (slot P L W r q d))) (hi (slot P L W r q d))) :
    n ≤ d ∧ slot P L W r q n = cp h b := by
  let v := slot P L W r q d
  obtain ⟨_,_,rd,_,_,_⟩ := slot_locates trees ar lr maps d
  change IU4102.rel L (rank P.I r) d.v (rank P.I (lo v)) at rd
  obtain ⟨m,rm,nm,bm⟩ := desc
  have ⟨uEq,dEq⟩ := trees.spaced.noOverlap u (rank P.I r) m.v d.v
    (rank P.I (lo v)) ua (active_mem ar) rm rd
  have nd : n ≤ d := N.ext dEq ▸ nm
  obtain ⟨x,F,rn,⟨v',_,sv,pa⟩,rf,fx⟩ := slot_locates trees ar lr maps n
  let c := slot P L W r q n
  change IU4102.rel L (rank P.I r) n.v (rank P.I (lo c)) at rn
  have rr : rank P.I (lo c) = rank P.I h := ladderRankUnique trees.ladders rn (uEq ▸ nh)
  have hh : lo c = h :=
    N.ext (IU4103.unique P.index (rr ▸ active_slot trees ar lr q n) ah)
  have mv : v' = (S n).v := IU4103.succEq P.H sv (original_succ n)
  have pa' : IU4103.past q (S n).v x := mv ▸ pa
  have xx := IU4103.pastUnique P.H pa' (omega_initial P.H maps (S n)).2.1
  change IU4102.val (wordBank W (rank P.I h))
    (initial (slotWord W (rank P.I (lo v)) (hi v)) (S n)) b.v at bm
  rw [slot_word_initial trees ar lr maps d,nested_omega_initial P.H maps (monoS nd),← xx,← rr] at bm
  rw [word_bank_read trees.words rf] at bm
  obtain ⟨J,rj,g,_,_⟩ := trees.words.slots (rank P.I r) n.v (rank P.I (lo c)) (S n).v
    (active_mem ar) rn (original_succ n)
  have gg := trees.words.distinct _ _ _ rf rj
  rw [← gg] at g
  have bb := N.ext (IU4103.unique g fx bm)
  exact ⟨nd,(IU4101DenseMixed.pair_split c).symm.trans (by rw [hh,bb])⟩

theorem freeze_target_closed {P : RawPlan M} {L W U R S T : M.obj}
    (trees : AddressTrees M.omega P.a L W)
    {m : N M} (rows : Rows P L W U R S T m) (c : N M) :
    TargetClosed P L W (freezeRoster P L W R S T c m) := by
  intro i j h v _ vi u uu n a b aa na desc
  obtain ⟨k,km,pm⟩ := (roster_membership P L W R S T c m i j).mp h
  obtain ⟨d,dc,dp⟩ := pm
  have dC : d < c := (show lo (rowFreeze P L W R S T c k) = c from lo_tab _ _) ▸ dc
  have pairRead := (freeze_read P L W (ranked R k) (read M S k.v) (read M T k.v) dC).symm.trans dp
  have left : slot P L W (ranked R k) (read M S k.v) d = i := by
    simpa only [lo_cp] using congrArg lo pairRead
  have right : slot P L W (ranked R k) (read M T k.v) d = j := by
    simpa only [hi_cp] using congrArg hi pairRead
  have vr : rank P.I (lo i) = v := (active_read vi).1
  have rk : lo (slot P L W (ranked R k) (read M T k.v) d) = lo i := by
    rw [← left]
    simp only [slot,lo_cp]
  have v' : v = rank P.I (lo (slot P L W (ranked R k) (read M T k.v) d)) := by rw [rk,vr]
  rw [← right,v'] at desc
  obtain ⟨nd,eb⟩ := target_ancestor_slot trees (rows.activeRanks k km) (rows.limitRanks k km)
    (rows.moved k km).1 d uu aa na desc
  have nc := IU823FO.llt nd dC
  refine ⟨slot P L W (ranked R k) (read M S k.v) n,
    (roster_membership P L W R S T c m _ _).mpr ⟨k,km,n,?_,?_⟩⟩
  · exact (show lo (rowFreeze P L W R S T c k) = c from lo_tab _ _).symm ▸ nc
  · exact (freeze_read P L W (ranked R k) (read M S k.v) (read M T k.v) nc).trans
      (congrArg (cp (slot P L W (ranked R k) (read M S k.v) n)) eb)

theorem append_meets_iff {w w' i j : N M} : Meets (append w w') i j ↔ Meets w i j ∨ Meets w' i j := by
  constructor
  · rintro ⟨k,h,e⟩
    rw [append_length] at h
    rcases IU823FO.split_sum (lo w) (lo w') k h with left|⟨a,sa,rfl⟩
    · exact .inl ⟨k,left,((append_left w w').2 k left).symm.trans e⟩
    · exact .inr ⟨a,sa,(append_read_right w w' sa).symm.trans e⟩
  · rintro (⟨k,h,e⟩|⟨k,h,e⟩)
    · exact ⟨k,tll h (append_left w w').1,((append_left w w').2 k h).trans e⟩
    · exact ⟨plus (lo w) k,(append_length w w').symm ▸ strictR _ h,(append_read_right w w' h).trans e⟩

/-- One literal finite extension of the old matching by the complete
arbitrary past of every old path through the common chosen cutoff.
No path is recomputed, and the old temporary action completes the
result. All target ancestors, not only immediate parents, are kept. -/
theorem actual_closed_freeze_extension {P : RawPlan M} {L W U R S T : M.obj}
    (trees : AddressTrees M.omega P.a L W) (act : TreeAction M.omega P.a L W U)
    {w m : N M} (old : ClosedShape P L W w) (com : Completes P.a P.I U w)
    (rows : Rows P L W U R S T m) (c : N M) :
    let v := append w (freezeRoster P L W R S T c m)
    Pre w v ∧ ClosedShape P L W v ∧ Completes P.a P.I U v := by
  let f := freezeRoster P L W R S T c m
  let v := append w f
  have ff := whole_roster_freeze trees act rows c
  have oldR : Respects P U w := by
    intro i j ij
    have a := old.2.2 i j ij
    exact ⟨old.1.2.1 i j ij,com i j ij _ (active_mem a) a⟩
  have rel : Respects P U v := fun i j ij => (append_meets_iff.mp ij).elim (oldR i j) (ff.1 i j)
  obtain ⟨consistent,par⟩ := respects_coherence act rel
  have pre : Pre w v := ⟨(append_left w f).1,fun j hj => ((append_left w f).2 j hj).symm⟩
  refine ⟨pre,⟨⟨consistent,fun i j ij => (rel i j ij).1,par⟩,?_,?_⟩,?_⟩
  · intro i j ij a aa ai u ua n h b hh nu d
    rcases append_meets_iff.mp ij with o|nf
    · obtain ⟨k,ku⟩ := old.2.1 i j o a aa ai u ua n h b hh nu d
      exact ⟨k,append_meets_iff.mpr (.inl ku)⟩
    · obtain ⟨k,ku⟩ := freeze_target_closed trees rows c i j nf a aa ai u ua n h b hh nu d
      exact ⟨k,append_meets_iff.mpr (.inr ku)⟩
  · intro i j ij
    rcases append_meets_iff.mp ij with o|nf
    · exact old.2.2 i j o
    · obtain ⟨k,km,pm⟩ := (roster_membership P L W R S T c m i j).mp nf
      obtain ⟨d,dc,dp⟩ := pm
      have dC : d < c := (show lo (rowFreeze P L W R S T c k) = c from lo_tab _ _) ▸ dc
      have eq := (freeze_read P L W (ranked R k) (read M S k.v) (read M T k.v) dC).symm.trans dp
      have left : slot P L W (ranked R k) (read M S k.v) d = i := by simpa only [lo_cp] using congrArg lo eq
      exact left ▸ active_slot trees (rows.activeRanks k km) (rows.limitRanks k km) (read M S k.v) d
  · intro i j ij a _ av
    have e := (active_read av).1
    exact e ▸ (rel i j ij).2

end IU4101ClosedPathFreeze
