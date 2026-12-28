import IU4102PreparedSplitRecord

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101MarkerSpine
open IU4101CanonicalRawPoint IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101NumericBorel IU4101LimitActualPath
open IU4101PhysicalLabelWord IU4101PhysicalRecordRestriction IU4101RenderedRestrictionWords
open IU4101OrdinalWords IU4101SuccessorRecords IU4101PhysicalCandidate IU4101PhysicalPacketRoster
open IU4101OrdinalRecordRoster IU4101FreeSlotAction IU4101LimitMarkerDigits
open IU4101PhysicalConeAction IU4101LimitRungClasses Classical
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M) {d t i v u f g : M.obj} {r k j : N M}

def AvailableRecord (s : Setting M) (d t v : M.obj) (k : N M) :=
  LogicalRecord s.P s.B s.C s.E t (beforeRank s.P (rankIndex s.P v)) (rankIndex s.P v)
    (realize s.P s.B s.C s.E d (full s d v k))

theorem twin_available (ok : LogicalRecord s.P s.B s.C s.E t (beforeRank s.P r) r (dataAt s d r k)) :
    dataAt s d r k = dataAt s t r (twin s d t r k) := by
  obtain ⟨l,el⟩ := ranked_record_onto ok
  have ev : dataAt s d r k = dataAt s t r l := el.symm
  rw [twin,pick_spec (p:=fun l => dataAt s d r k = dataAt s t r l) (y:=l) ev
    (fun _ f' => ranked_record_inj (f'.symm.trans ev))]
  exact ev

theorem terminal_parent (hr : Lim s r)
    (hops : ∀ n : N M, n < j → Hop s d t (rungIndex s.P s.L r n))
    (vals : ∀ n : N M, n < j → read M g n.v = (shift s d t f r n).v) :
    ParentDisplay s.P s.B s.C s.E d t (rowPkt s d f r j) (rowPkt s t g r j) := by
  rcases casesN j with rfl|⟨m,rfl⟩
  · have root := fun x y => (along_exact s.P s.L s.B s.C s.E x y r 0).2.2.2.2.1 rfl
    exact no_parent (root _ _) (root _ _)
  exact inherited_along s hr.1 hr.2 (along_display s hr.1 hr.2 hops vals (next m))

theorem terminal_display (hr : Lim s r)
    (hops : ∀ n : N M, n < j → Hop s d t (rungIndex s.P s.L r n))
    (vals : ∀ n : N M, n < S j → read M g n.v = (shift s d t f r n).v)
    (ok : LogicalRecord s.P s.B s.C s.E t (beforeRank s.P (rungIndex s.P s.L r j))
      (rungIndex s.P s.L r j) (realize s.P s.B s.C s.E d (rowPkt s d f r j))) :
    Display s.P s.B s.C s.E d t (rungIndex s.P s.L r j) (rowPkt s d f r j) (rowPkt s t g r j) := by
  have pa := terminal_parent s hr hops (fun n hn => vals n (IU823FO.trans hn (next j)))
  obtain ⟨pr,pre⟩ := rung_predecessor s.trees s.zero s.allocation hr.1 hr.2 j
  obtain ⟨a₁,a₂,a₃,_⟩ := along_exact s.P s.L s.B s.C s.E d f r j
  obtain ⟨b₁,b₂,b₃,_⟩ := along_exact s.P s.L s.B s.C s.E t g r j
  have v := (rung_info s hr.1 hr.2 j).1
  rw [vals j (next j),asN_v] at b₃
  unfold rowPkt at ok
  rw [a₃] at ok
  have eq := a₃.trans ((twin_available s (d:=d) (k:=asN M (read M f j.v)) ok).trans b₃.symm)
  have go := display (a₁.trans b₁.symm) (a₂.trans b₂.symm)
    (by rw [a₁]; exact pr) (by rw [a₂]; exact v) (by rw [a₁,a₂]; exact .inl pre) pa eq
  rwa [a₂] at go

theorem addressed_match (ua : M.mem u s.P.a) (va : M.mem v s.P.a) (rel : IU4102.rel s.L u j.v v)
    (pre : Below (bookOf s h) d t v) (ok : AvailableRecord s d t v k) :
    ∃ l, Display s.P s.B s.C s.E d t (rankIndex s.P v) (full s d v k) (full s t v l) := by
  obtain ⟨e,ar⟩ := rank_index_actual (P:=s.P) ua
  have li : IU4102.lim (rank s.P.I (rankIndex s.P u)) := by
    rw [e]; exact (IU4103.typed s.trees.ladders.1 rel.choose_spec.1).1.2
  have rung := exact_rung_index (P:=s.P) s.trees ua rel
  have hops (m : N M) (mh : m < j) : Hop s d t (rungIndex s.P s.L (rankIndex s.P u) m) := by
    obtain ⟨am,rm⟩ := rung_info s ar li m
    rw [e] at rm
    have lower := ladderStrict s.trees.ladders rel rm mh
    exact rung_hop s (stop_below s h va pre lower) (IU4101.leOrd s.trees.height (.inl (active_mem am)))
      ar li (.inr rfl)
  obtain ⟨mp,rd⟩ := conversion s d t (slotWord s.W v k) (rankIndex s.P u) (S j)
  obtain ⟨l,el⟩ := number_at s ua rel mp
  unfold AvailableRecord full at ok
  rw [all_packet_addressed s.trees ua rel,← rung] at ok
  have paired := terminal_display s ⟨ar,li⟩ hops rd ok
  rw [rung] at paired
  refine ⟨l,?_⟩
  unfold full
  rw [all_packet_addressed s.trees ua rel,all_packet_addressed s.trees ua rel,el]
  exact paired

theorem successor_match (va : M.mem v s.P.a) (pr : IU4102.succ i v)
    (pre : Below (bookOf s h) d t v) (ok : AvailableRecord s d t v k) :
    Matched (bookOf s h) d t v k := by
  by_cases free : unaddressed s.P.a s.L v
  · obtain ⟨l,el⟩ := ranked_record_onto ok
    refine ⟨l,(successor_display s h pr d t k l).mpr ?_⟩
    let r := rankIndex s.P v
    have ar : active s.P r := (rank_index_actual va).2
    have prec := before_rank_actual ar s.trees.height ((rank_index_actual va).1.symm ▸ pr)
    rw [all_packet_free free,all_packet_free free]
    unfold full at el
    rw [all_packet_free free] at el
    obtain ⟨a₁,a₂,pa,_,_⟩ := packet_at_fields s.P s.B s.C s.E d r k (noParent M)
    obtain ⟨b₁,b₂,pb,fb,_⟩ := packet_at_fields s.P s.B s.C s.E t r l (noParent M)
    have pi := display (a₁.trans b₁.symm) (a₂.trans b₂.symm)
      (by rw [a₁]; exact prec.2) (by rw [a₂]; exact ar)
      (by rw [a₁,a₂]; exact .inl (by rw [prec.1,(rank_index_actual va).1]; exact pr))
      (no_parent pa pb) (fb.trans el).symm
    rwa [a₂] at pi
  unfold unaddressed at free
  obtain ⟨u,m,ua,rel⟩ := Classical.byContradiction free
  have lim := (IU4103.typed s.trees.ladders.1 rel.choose_spec.1).1.2
  have mw := (s.trees.spaced.omegaSlots u ua lim m).mp ⟨_,rel⟩
  obtain ⟨l,pair⟩ := addressed_match s h ua va (j:=⟨m,mw⟩) rel pre ok
  exact ⟨l,(successor_display s h pr d t k l).mpr pair⟩

theorem successor_shared (va : M.mem v s.P.a) (pr : IU4102.succ i v)
    (pre : Below (bookOf s h) d t v) (k : N M) :
    Matched (bookOf s h) d t v k ↔ OnShared (bookOf s h) d t v k :=
  ⟨fun ⟨_,p⟩ => same_onShared _ p, fun on =>
    successor_match s h va pr pre (record_at_split s h va pr pre on)⟩

/-- The coincidence test at any first differing rank, including the case
where one alphabet is a proper subset of the other. -/
theorem matched_iff (ht : M.mem t s.P.X) (va : M.mem v s.P.a)
    (pre : Below (bookOf s h) d t v) (k : N M) {D₀ : M.obj} (act : Actual s h D₀) :
    Matched (bookOf s h) d t v k ↔ OnShared (bookOf s h) d t v k := by
  by_cases z : IU4102.void v
  · rw [IU4103.emptyEq s.P.H z s.zero]
    exact zero_shared s h act ht
  by_cases suc : ∃ u, IU4102.succ u v
  · obtain ⟨_,pr⟩ := suc
    exact successor_shared s h va pr pre k
  obtain ⟨e,ar⟩ := rank_index_actual (P:=s.P) va
  have hr : Lim s (rankIndex s.P v) := ⟨ar,by rw [e]; exact ⟨z,suc⟩⟩
  have eq := limit_shared s h ht hr (d:=d) (by rwa [e]) k
  rwa [e] at eq

#print axioms addressed_match
#print axioms successor_match
#print axioms successor_shared
#print axioms matched_iff
end IU4102PreparedSplit
