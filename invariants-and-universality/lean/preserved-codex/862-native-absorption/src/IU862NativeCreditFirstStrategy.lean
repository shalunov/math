import IU862NativeCreditReplayI

/-! Extended finite histories of an internal winning first-player
strategy form a coded decreasing clopen tree inside the original event.
The finite credits are legal against the literal arbitrary cylinder law. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 7100000
set_option maxRecDepth 7500

variable {Γ : Type u} {C : Ctx M Γ}

def AcceptedLevel (M : Model.{u}) (s : Fn M) (n : N M) :=
  collect M fun x => M.mem x (IU882.C M) ∧ AcceptedPrefix s n (view M x)

theorem acceptedLevel_spec {s : Fn M} (hs : Inside s) (n : N M) (x : M.obj) :
    M.mem x (AcceptedLevel M s n) ↔ M.mem x (IU882.C M) ∧ AcceptedPrefix s n (view M x) := by
  apply collect_spec
  obtain ⟨D,d⟩ := sep (IU882.C M)
    (dAcceptedPrefix (FnV.fixed hs) (Num.const n) (RV.view (V.root M)))
  exact ⟨D,d⟩

theorem vAcceptedLevel {s : Fn M} (hs : Inside s) {n : Γ → N M} (dn : Num C n) :
    V C (fun t => AcceptedLevel M s (n t)) := by
  apply V.spec (r:=fun t U => ∀ x, M.mem x U ↔ M.mem x (IU882.C M) ∧ AcceptedPrefix s (n t) (view M x))
  · apply D.all
    let x := V.last C.up
    exact (x.mem (V.last C).up).iff
      ((x.mem (V.const _)).and (dAcceptedPrefix (FnV.fixed hs) dn.up.up (RV.view x)))
  · exact fun t U => ⟨fun h => M.ext _ _ fun x => (h x).trans (acceptedLevel_spec hs _ x).symm,
      by rintro rfl; exact acceptedLevel_spec hs _⟩

theorem acceptedLevel_local {s : Fn M} (hs : Inside s) (n : N M) :
    TapeLocal M (AcceptedLevel M s n) n := by
  intro x y e
  simp only [acceptedLevel_spec hs,view_eq]
  exact ⟨fun h => ⟨(C_spec _).mpr ⟨y,rfl⟩,(accepted_prefix_local hs e).mp h.2⟩,
    fun h => ⟨(C_spec _).mpr ⟨x,rfl⟩,(accepted_prefix_local hs e).mpr h.2⟩⟩

theorem acceptedLevel_clopen {s : Fn M} (hs : Inside s) (n : N M) :
    InternallyClopen M (AcceptedLevel M s n) :=
  ⟨fun x h => ((acceptedLevel_spec hs n x).mp h).1,n,acceptedLevel_local hs n⟩

def AcceptedBank (M : Model.{u}) (s : Fn M) :=
  InternalGraph M M.omega (fun n => AcceptedLevel M s (asN M n))

theorem acceptedBank_graph {s : Fn M} (hs : Inside s) :
    GraphOn M M.omega (AcceptedBank M s) (fun n => AcceptedLevel M s (asN M n)) :=
  internal_graph_spec (vAcceptedLevel hs (Num.norm (V.root M)))

theorem acceptedBank_read {s : Fn M} (hs : Inside s) (n : N M) :
    read M (AcceptedBank M s) n.v = AcceptedLevel M s n := by
  rw [at_read (acceptedBank_graph hs) n.ok,asN_v]

theorem acceptedBank_maps {s : Fn M} (hs : Inside s) :
    Maps M M.omega (ActualBorel M) (AcceptedBank M s) :=
  maps_of_graph (acceptedBank_graph hs) (fun i _ => by
    obtain ⟨sub,_,loc⟩ := acceptedLevel_clopen hs (asN M i)
    exact actualBorel_open ⟨sub,tapeLocal_open loc⟩)

theorem acceptedBank_down {s : Fn M} (hs : Inside s) :
    Decreasing M (AcceptedBank M s) := by
  intro i j h x e
  simp only [acceptedBank_read hs,acceptedLevel_spec hs] at e ⊢
  exact ⟨e.1,accepted_prefix_down h e.2⟩

def AcceptedClosed (M : Model.{u}) (s : Fn M) :=
  ClopenDiff M (IU882.C M) (RosterUnion M (ComplementRoster M (AcceptedBank M s)))

theorem acceptedClosed_borel {s : Fn M} (hs : Inside s) :
    M.mem (AcceptedClosed M s) (ActualBorel M) :=
  (actualBorel_sigma M).2.2.1 _ ((actualBorel_sigma M).2.2.2 _ (complementRoster_maps (acceptedBank_maps hs)))

theorem acceptedClosed_spec {s : Fn M} (hs : Inside s) (x : M.obj) :
    M.mem x (AcceptedClosed M s) ↔ ∀ n : N M, M.mem x (read M (AcceptedBank M s) n.v) := by
  simp only [AcceptedClosed,clopenDiff_spec,rosterUnion_spec,complementRoster_read,
    acceptedBank_read hs,acceptedLevel_spec hs]
  exact ⟨fun ⟨a,b⟩ n => ⟨a,Classical.byContradiction (fun h => b ⟨a,n,a,fun e => h e.2⟩)⟩,
    fun h => ⟨(h 0).1,fun ⟨_,n,_,k⟩ => k (h n)⟩⟩

theorem acceptedClosed_sub_event {g E : M.obj} {initial : N M} {s : Fn M}
    (p : ProjectiveCylinders M (NumberCuts M) (CutOne M) (CutOperator M false) g)
    (hs : Inside s) (w : CreditStrategyI M g E initial s) :
    M.sub (AcceptedClosed M s) E := by
  intro x z
  have t := (acceptedClosed_spec hs x).mp z
  have v := t 0
  rw [acceptedBank_read hs,acceptedLevel_spec hs] at v
  obtain ⟨r,rfl⟩ := (C_spec _).mp v.1
  apply accepted_branch_wins p hs w
  intro n
  have h := t n
  rw [acceptedBank_read hs,acceptedLevel_spec hs,view_eq] at h
  exact h.2

def WeightedAccepted (M : Model.{u}) (initial : N M) (s : Fn M) (n : N M) (x : Real M) :=
  if AcceptedPrefix s n x then AnnouncedCredit M
    (AtCredit initial (ReplayOffer false s x) (ReplayAnswer false s x) n) else M.empty

theorem vWeightedAccepted {initial : N M} {s : Γ → Fn M} {n : Γ → N M} {x : Γ → Real M}
    (ds : FnV C s) (dn : Num C n) (dx : RV C x) :
    V C (fun t => WeightedAccepted M initial (s t) (n t) (x t)) :=
  V.ite (dAcceptedPrefix ds dn dx) (vAnnouncedCredit
    (numAtCredit initial (fnReplayOffer false ds dx) (fnReplayAnswer false ds dx) dn)) (V.const _)

def CreditGraphI (M : Model.{u}) (initial : N M) (s : Fn M) :=
  InternalGraph M (WeightDomain M) (fun z =>
    WeightedAccepted M initial s (asN M (First M z)) (view M (Second M z)))

theorem creditGraphI_graph {initial : N M} {s : Fn M} (hs : Inside s) :
    GraphOn M (WeightDomain M) (CreditGraphI M initial s) (fun z =>
      WeightedAccepted M initial s (asN M (First M z)) (view M (Second M z))) :=
  internal_graph_spec (vWeightedAccepted (FnV.fixed hs) (Num.norm (vFirst (V.root M)))
    (RV.view (vSecond (V.root M))))

theorem creditGraphI_read {initial : N M} {s : Fn M} (hs : Inside s) (n : N M) (x : Real M) :
    TapeMassAt M (CreditGraphI M initial s) n x = WeightedAccepted M initial s n x := by
  unfold TapeMassAt
  rw [at_read (creditGraphI_graph hs) (pair_mem n.ok ((C_spec _).mpr ⟨x,rfl⟩)),
    first_ord,second_ord,asN_v,view_eq]

theorem weightedAccepted_mem (initial : N M) (s : Fn M) (n : N M) (x : Real M) :
    M.mem (WeightedAccepted M initial s n x) (NumberCuts M) := by
  unfold WeightedAccepted
  split
  · exact announcedCredit_mem _
  · exact numerical_zero M

theorem creditGraphI_maps {initial : N M} {s : Fn M} (hs : Inside s) :
    Maps M (WeightDomain M) (NumberCuts M) (CreditGraphI M initial s) :=
  maps_of_graph (creditGraphI_graph hs) (fun _ _ => weightedAccepted_mem _ _ _ _)

theorem announced_le_of_mem {U : M.obj} (u : M.mem U (NumberCuts M)) {i : N M} (e : M.mem i.v U) :
    M.sub (AnnouncedCredit M i) U := by
  by_cases z : i = 0
  · rw [z,announcedCredit_zero]
    exact fun q h => (M.empty_spec q h).elim
  · rw [AnnouncedCredit,ite_eq_right z]
    intro q qin
    have ⟨hq,l⟩ := (rationalCut_spec _ _).mp qin
    have ei := qCode_read (((numerical_cut_spec _).mp u).1 _ e)
    have eq := qCode_read hq
    rw [← eq]
    exact numerical_cut_down u (by rwa [cutHas,ei]) l

theorem accepted_child_offer {s : Fn M} (hs : Inside s) {n b : N M} {x : Real M}
    (a : AcceptedPrefix s n x) (bin : b = 0 ∨ b = 1) :
    AcceptedPrefix s (S n) (ChildTape M x n b) ↔ LegalChoice (ReplayOffer false s x n) b := by
  have e := child_tape_prefix x n b
  have z : bool b = b := by rcases bin with rfl|rfl <;> simp [IU823FO.bool,nz]
  rw [accepted_prefix_step,← (accepted_prefix_local hs e),replayOffer_local false hs e,
    child_tape_bit,ite_eq_left rfl,z]
  exact and_iff_right a

theorem weighted_child {initial : N M} {s : Fn M} (hs : Inside s) {n b : N M} {x : Real M}
    (a : AcceptedPrefix s n x) (bin : b = 0 ∨ b = 1) :
    WeightedAccepted M initial s (S n) (ChildTape M x n b) =
      AnnouncedCredit M (PickCredit (ReplayOffer false s x n) b) := by
  have e := child_tape_prefix x n b
  have z : bool b = b := by rcases bin with rfl|rfl <;> simp [IU823FO.bool,nz]
  have cred : AtCredit initial (ReplayOffer false s (ChildTape M x n b))
      (ReplayAnswer false s (ChildTape M x n b)) (S n) =
      PickCredit (ReplayOffer false s x n) b := by
    simp only [AtCredit,sn,ite_false,pred_s,replayAnswer_raw]
    rw [replayOffer_local false hs e,child_tape_bit,ite_eq_left rfl,z]
  rw [WeightedAccepted,accepted_child_offer hs a bin,cred]
  split
  · rfl
  · rename_i no
    have pp : PickCredit (ReplayOffer false s x n) b = 0 := by
      rcases bin with rfl|rfl
      · rw [PickCredit,ite_eq_left rfl]
        exact not_not.mp (fun h => no (.inl ⟨rfl,h⟩))
      · rw [PickCredit,ite_eq_right (@nz M)]
        exact not_not.mp (fun h => no (.inr ⟨rfl,h⟩))
    rw [pp,announcedCredit_zero]

theorem creditGraphI_conserves {g A : M.obj} {initial : N M} {s : Fn M}
    (p : ProjectiveCylinders M (NumberCuts M) (CutOne M) (CutOperator M false) g)
    (hs : Inside s) (w : CreditStrategyI M g A initial s) :
    CreditConserves M (CreditGraphI M initial s) := by
  intro n x
  simp only [creditGraphI_read hs]
  by_cases a : AcceptedPrefix s n x
  · have h := (raw_replay_legal_offer p hs w x n a).2.2
    rw [weighted_child hs a (.inl rfl),weighted_child hs a (.inr rfl),
      PickCredit,ite_eq_left rfl,PickCredit,ite_eq_right (@nz M),WeightedAccepted,ite_eq_left a]
    exact announced_le_of_mem (cutAdd_mem (announcedCredit_mem _) (announcedCredit_mem _)) h
  · rw [WeightedAccepted,ite_eq_right a]
    exact fun q h => (M.empty_spec q h).elim

theorem creditGraphI_reject {initial : N M} {s : Fn M} (hs : Inside s) {n : N M} {x : Real M}
    (a : ¬ M.mem x.v (read M (AcceptedBank M s) n.v)) :
    TapeMassAt M (CreditGraphI M initial s) n x = M.empty := by
  rw [creditGraphI_read hs,WeightedAccepted,ite_eq_right]
  intro e
  apply a
  simpa only [acceptedBank_read hs,acceptedLevel_spec hs,view_eq] using
    show M.mem x.v (IU882.C M) ∧ AcceptedPrefix s n x from ⟨(C_spec _).mpr ⟨_,rfl⟩,e⟩

theorem creditGraphI_accept {g A : M.obj} {initial : N M} {s : Fn M}
    (p : ProjectiveCylinders M (NumberCuts M) (CutOne M) (CutOperator M false) g)
    (hs : Inside s) (w : CreditStrategyI M g A initial s)
    (initial_mem : ∀ x : Real M, M.mem initial.v (TapeMassAt M g 0 x))
    {n : N M} {x : Real M} (a : M.mem x.v (read M (AcceptedBank M s) n.v)) :
    M.sub (TapeMassAt M (CreditGraphI M initial s) n x) (TapeMassAt M g n x) := by
  have A : AcceptedPrefix s n x := (by simpa only [acceptedBank_read hs,acceptedLevel_spec hs,view_eq] using a :
    M.mem x.v (IU882.C M) ∧ AcceptedPrefix s n x).2
  rw [creditGraphI_read hs,WeightedAccepted,ite_eq_left A]
  apply announced_le_of_mem (p.1.2 _ (pair_mem n.ok ((C_spec _).mpr ⟨_,rfl⟩)))
  rcases casesN n with rfl|⟨j,rfl⟩
  · simpa only [AtCredit,ite_true,TapeMassAt] using initial_mem x
  · have f := accepted_prefix_step.mp A
    have h := legal_choice_preserves_capacity (raw_replay_legal_offer p hs w x j f.1) f.2
    simp only [AtCredit,sn,ite_false,pred_s,replayAnswer_raw]
    have pref : TapePrefix M (S j) x (ChildTape M x j (bit x j)) :=
      (tape_prefix_to_child j (bit x j) x x).mpr ⟨fun _ _ => rfl,(bit_bool _ _).symm⟩
    rw [p.2.2.1 _ _ _ pref]
    exact h.2

theorem creditGraphI_root {initial : N M} {s : Fn M} (hs : Inside s) (x : Real M) :
    TapeMassAt M (CreditGraphI M initial s) 0 x = AnnouncedCredit M initial := by
  have a : AcceptedPrefix s 0 x := fun j h => (lt0 j h).elim
  rw [creditGraphI_read hs,WeightedAccepted,ite_eq_left a]
  simp only [AtCredit,ite_true]

theorem first_player_closed_lower {Borel laws A : M.obj} {q : QPos M} {s : Fn M}
    (μ : CodedRowProbabilities M Borel laws) (ad : AD M) (cancel : BoundedCutCancel M)
    (q1 : QLt q (qOne M)) (hs : Inside s)
    (w : CreditStrategyI M (ProductWeight M laws) A (EncodeCredit q) s) :
    ∃ K, M.mem K (ActualBorel M) ∧ ModelOpen M (ClopenDiff M (IU882.C M) K) ∧
      M.sub K A ∧ M.sub (RationalCut M q) (read M (ActualMeasure M (ProductClopen M laws)) K) := by
  let p := numeric_product_weights μ
  have c := acceptedClosed_borel hs
  have z : ∀ x : Real M, M.mem (EncodeCredit q).v (TapeMassAt M (ProductWeight M laws) 0 x) := by
    intro x
    rw [encodeCredit_val,TapeMassAt,p.2.1]
    exact (rationalCut_has _ _).mpr q1
  let x : Real M := tape (fun _ => 0)
  have h := credit_closed_lower μ ad cancel (creditGraphI_maps (initial:=EncodeCredit q) hs)
    (creditGraphI_conserves p hs w) (acceptedBank_maps hs) (acceptedBank_down hs) c
    (acceptedClosed_spec hs) (fun j => by rw [acceptedBank_read hs]; exact acceptedLevel_local hs j)
    (fun _ _ => creditGraphI_accept p hs w z) (fun _ _ => creditGraphI_reject hs) x
  rw [creditGraphI_root hs,announcedCredit_code] at h
  refine ⟨_,c,?_,acceptedClosed_sub_event p hs w,h⟩
  have op (n : N M) : ModelOpen M (read M (ComplementRoster M (AcceptedBank M s)) n.v) := by
    rw [complementRoster_read,acceptedBank_read hs]
    refine ⟨tapeDiff_sub (fun _ a => a),?_⟩
    apply tapeLocal_open (n:=n)
    intro a b e
    simp only [clopenDiff_spec,not_congr (acceptedLevel_local hs n a b e)]
    exact and_congr ⟨fun _ => (C_spec _).mpr ⟨b,rfl⟩,fun _ => (C_spec _).mpr ⟨a,rfl⟩⟩ Iff.rfl
  have i := rosterUnion_open op
  have e : ClopenDiff M (IU882.C M) (AcceptedClosed M s) =
      RosterUnion M (ComplementRoster M (AcceptedBank M s)) := by
    apply M.ext
    intro y
    simp only [AcceptedClosed,clopenDiff_spec]
    exact ⟨fun ⟨a,b⟩ => Classical.byContradiction (fun h => b ⟨a,h⟩),fun a =>
      ⟨((rosterUnion_spec _ _).mp a).1,fun e => e.2 a⟩⟩
  exact e.symm ▸ i

end IU862.Native.Arithmetic
end
