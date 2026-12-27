import InternalDouchaCuts16410
import SINRadius16410
import Iteration16410

/-! Actual model-finite scans of positive rational edge codes.
The empty total uses the special code (0,1), not a Radius. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8500000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def PositiveCode (M : ZFCModel.{0}) (o z c : M.obj) : Prop :=
  ∃ a b, c = M.ordered a b ∧ IsRadius M o z a b

theorem dPositiveCode (M : ZFCModel.{0}) (o z c : Nat) :
    M.D (fun s => PositiveCode M (s o) (s z) (s c)) := by
  unfold PositiveCode
  repeat first | apply dIsRadius | apply D.orderedEq | apply D.both | apply D.some

theorem positive_code (q : Radius M) :
    PositiveCode M M.omega M.empty (M.ordered q.num q.den) :=
  ⟨q.num,q.den,rfl,q.numNat,q.denNat,q.numPos,q.denPos⟩

theorem positive_code_radius {c : M.obj} (h : PositiveCode M M.omega M.empty c) :
    ∃ q : Radius M, c = M.ordered q.num q.den := by
  obtain ⟨a,b,e,h⟩ := h
  exact ⟨⟨a,b,h.1,h.2.1,h.2.2.1,h.2.2.2⟩,e⟩

def BudgetStep (M : ZFCModel.{0}) (o z one p b t : M.obj) : Prop :=
  PositiveCode M o z b ∧ PositiveCode M o z t ∧
    ((p = M.ordered z one ∧ t = b) ∨
     ∃ a d c f u v, p = M.ordered a d ∧ b = M.ordered c f ∧
       t = M.ordered u v ∧ IsRadius M o z a d ∧ Add M z one a d c f u v)

theorem dBudgetStep (M : ZFCModel.{0}) (o z one p b t : Nat) :
    M.D (fun s => BudgetStep M (s o) (s z) (s one) (s p) (s b) (s t)) := by
  unfold BudgetStep
  repeat first | apply dPositiveCode | apply dIsRadius | apply dAdd | apply D.orderedEq |
    apply D.equal | apply D.both | apply D.either | apply D.some

private theorem budget_step_exists {p b : M.obj}
    (hp : p = M.ordered M.empty M.one ∨ PositiveCode M M.omega M.empty p)
    (hb : PositiveCode M M.omega M.empty b) :
    ∃ t, BudgetStep M M.omega M.empty M.one p b t := by
  rcases hp with hp|hp
  · exact ⟨b,hb,hb,.inl ⟨hp,rfl⟩⟩
  · obtain ⟨q,rfl⟩ := positive_code_radius hp
    obtain ⟨r,rfl⟩ := positive_code_radius hb
    obtain ⟨s,hs⟩ := radius_sum_exists q r
    exact ⟨_,positive_code r,positive_code s,.inr
      ⟨q.num,q.den,r.num,r.den,s.num,s.den,rfl,rfl,rfl,
        ⟨q.numNat,q.denNat,q.numPos,q.denPos⟩,hs⟩⟩

private theorem budget_zero_step {b t : M.obj}
    (h : BudgetStep M M.omega M.empty M.one (M.ordered M.empty M.one) b t) : t = b := by
  rcases h.2.2 with ⟨_,e⟩|⟨a,d,_,_,_,_,p,_,_,q,_⟩
  · exact e
  · exact (q.2.2.1 ((ordered_inj p).1.symm)).elim

private def Transition (M : ZFCModel.{0}) (o z one n e x y : M.obj) : Prop :=
  ∃ i p j t, x = M.ordered i p ∧ y = M.ordered j t ∧ j = M.succ i ∧
    ((M.mem i n ∧ ∃ b, M.atPair e i b ∧ BudgetStep M o z one p b t) ∨
      (¬M.mem i n ∧ t = p))

private theorem dTransition (M : ZFCModel.{0}) (o z one n e x y : Nat) :
    M.D (fun s => Transition M (s o) (s z) (s one) (s n) (s e) (s x) (s y)) := by
  unfold Transition
  repeat first | apply dBudgetStep | apply D.orderedEq | apply D.succEq |
    apply D.atPair | apply D.atom | apply D.equal | apply D.both | apply D.either |
    apply D.neg | apply D.some

private theorem budget_transition {A P e n Q : M.obj}
    (decode : ∀ c, M.mem c A ↔ c = M.ordered M.empty M.one ∨ PositiveCode M M.omega M.empty c)
    (Pprod : M.Product M.omega A P) (E : M.Map e n Q)
    (pos : ∀ i, M.mem i n → PositiveCode M M.omega M.empty (M.app e i)) :
    ∃ f, M.Map f P P ∧ ∀ i p, M.mem i M.omega → M.mem p A →
      ∃ t, M.mem t A ∧ M.app f (M.ordered i p) = M.ordered (M.succ i) t ∧
        (M.mem i n → BudgetStep M M.omega M.empty M.one p (M.app e i) t) := by
  classical
  let arg := push M.omega (push M.empty (push M.one (push n (M.env e))))
  obtain ⟨r,hr⟩ := M.relate P P arg
    (fun s => Transition M (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1))
    (dTransition M 5 6 7 8 9 0 1)
  change M.Rel P P r (Transition M M.omega M.empty M.one n e) at hr
  obtain ⟨f,hf,rd⟩ := select hr (fun x hx => by
    obtain ⟨i,p,hi,hp,rfl⟩ := (Pprod x).mp hx
    by_cases hn : M.mem i n
    · obtain ⟨t,ht⟩ := budget_step_exists ((decode p).mp hp) (pos i hn)
      exact ⟨_,(Pprod _).mpr ⟨_,_,M.laws.infinity.1.2 i hi,(decode t).mpr (.inr ht.2.1),rfl⟩,
        i,p,M.succ i,t,rfl,rfl,rfl,.inl ⟨hn,_,(E.2 i hn).2,ht⟩⟩
    · exact ⟨_,(Pprod _).mpr ⟨_,_,M.laws.infinity.1.2 i hi,hp,rfl⟩,
        i,p,M.succ i,p,rfl,rfl,rfl,.inr ⟨hn,rfl⟩⟩)
  refine ⟨f,hf,fun i p hi hp => ?_⟩
  have memP := (Pprod _).mpr ⟨i,p,hi,hp,rfl⟩
  obtain ⟨j,b,_,t,eq,out,rfl,w⟩ := rd _ memP
  obtain ⟨rfl,rfl⟩ := ordered_inj eq
  have memT := (hf.2 _ memP).1
  rw [out] at memT
  obtain ⟨_,_,_,hm,qeq⟩ := (Pprod _).mp memT
  refine ⟨t,(ordered_inj qeq).2 ▸ hm,out,fun hn => ?_⟩
  rcases w with ⟨_,c,hc,step⟩|⟨no,_⟩
  · exact (map_at E hc).symm ▸ step
  · exact (no hn).elim

private def Indexed (M : ZFCModel.{0}) (u i c : M.obj) : Prop :=
  ∃ v, v = M.ordered i c ∧ M.atPair u i v

private theorem dIndexed (M : ZFCModel.{0}) (u i c : Nat) :
    M.D (fun s => Indexed M (s u) (s i) (s c)) := by
  unfold Indexed
  sets16410

private theorem indexed_iff (u i c : M.obj) :
    Indexed M u i c ↔ M.atPair u i (M.ordered i c) :=
  ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩

theorem budget_omega_down {i n : M.obj} (hn : M.mem n M.omega) (hi : M.mem i n) :
    M.mem i M.omega := M.omega_ord.1 _ hn _ hi

theorem budget_zero_in_prefix {n : M.obj} (hn : M.mem n M.omega) :
    M.mem M.empty (M.succ n) := by
  rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hn with eq|h|h
  · exact (M.mem_succ _ _).mpr (.inr eq)
  · exact (M.mem_succ _ _).mpr (.inl h)
  · exact (M.laws.empty_spec _ h).elim

theorem budget_succ_in_prefix {i n : M.obj} (hn : M.mem n M.omega) (hi : M.mem i n) :
    M.mem (M.succ i) (M.succ n) := by
  have hw := M.laws.infinity.1.2 i (budget_omega_down hn hi)
  rcases M.omega_ord.2.2 _ _ hw hn with eq|h|h
  · exact (M.mem_succ _ _).mpr (.inr eq)
  · exact (M.mem_succ _ _).mpr (.inl h)
  · rcases (M.mem_succ _ _).mp h with ii|eq
    · exact (not_self M _ (M.omega_ord.2.1 _ hn _ hi _ ii)).elim
    · exact (not_self M _ (eq ▸ hi)).elim

structure BudgetTape (M : ZFCModel.{0}) (e n Q p : M.obj) : Prop where
  graph : M.Map p (M.succ n) Q
  initial : M.app p M.empty = M.ordered M.empty M.one
  next : ∀ i, M.mem i n → BudgetStep M M.omega M.empty M.one
    (M.app p i) (M.app e i) (M.app p (M.succ i))

/-- Each prefix itself has an internal rational representation.
The selecting graph is produced by the model's own well-ordering and
the trace uses the model's own omega recursion. -/
theorem budget_tape_exists {n Q e : M.obj} (hn : M.mem n M.omega)
    (Qprod : M.Product M.omega M.omega Q) (E : M.Map e n Q)
    (pos : ∀ i, M.mem i n → PositiveCode M M.omega M.empty (M.app e i)) :
    ∃ p, BudgetTape M e n Q p := by
  have zω := M.laws.infinity.1.1
  have oω := M.laws.infinity.1.2 M.empty zω
  let Z := M.ordered M.empty M.one
  have zQ : M.mem Z Q := (Qprod _).mpr ⟨_,_,zω,oω,rfl⟩
  obtain ⟨A,Ar⟩ := M.cut Q (push M.omega (push M.empty (M.env M.one)))
    (fun s => s 0 = M.ordered (s 2) (s 3) ∨ PositiveCode M (s 1) (s 2) (s 0))
    ((D.orderedEq M 0 2 3).either (dPositiveCode M 1 2 0))
  have decode (c) : M.mem c A ↔ c = Z ∨ PositiveCode M M.omega M.empty c := by
    refine ⟨fun h => ((Ar c).mp h).2,fun h => (Ar c).mpr ⟨?_,h⟩⟩
    rcases h with h|⟨a,b,eq,ha,hb,_,_⟩
    · exact h.symm ▸ zQ
    · exact (Qprod _).mpr ⟨a,b,ha,hb,eq⟩
  obtain ⟨P,Pr⟩ := M.cartesian M.omega A
  obtain ⟨f,F,step⟩ := budget_transition decode Pr E pos
  have init : M.mem (M.ordered M.empty Z) P :=
    (Pr _).mpr ⟨_,_,zω,(decode _).mpr (.inl rfl),rfl⟩
  obtain ⟨u,U,run⟩ := M.iterate F init
  have start : Indexed M u M.empty Z := (indexed_iff _ _ _).mpr run.1
  have next (i c) (hi : M.mem i M.omega) (hc : M.mem c A) (atI : Indexed M u i c) :
      ∃ t, M.mem t A ∧ Indexed M u (M.succ i) t ∧
        (M.mem i n → BudgetStep M M.omega M.empty M.one c (M.app e i) t) := by
    obtain ⟨t,ht,ft,read⟩ := step i c hi hc
    have mP := (Pr _).mpr ⟨i,c,hi,hc,rfl⟩
    refine ⟨t,ht,(indexed_iff _ _ _).mpr ?_,read⟩
    exact ft ▸ run.2 _ _ _ _ ((indexed_iff _ _ _).mp atI) (F.2 _ mP).2 rfl
  have all : ∀ i, M.mem i M.omega → ∃ c, M.mem c A ∧ Indexed M u i c := by
    refine M.induct (push A (M.env u))
      (fun s => ∃ c, M.mem c (s 1) ∧ Indexed M (s 2) (s 0) c)
      (D.some ((D.atom M 0 2).both (dIndexed M 3 1 0)))
      ⟨Z,(decode _).mpr (.inl rfl),start⟩ ?_
    rintro i hi ⟨c,hc,ic⟩
    obtain ⟨t,ht,it,_⟩ := next i c hi hc ic
    exact ⟨t,ht,it⟩
  obtain ⟨r,hr⟩ := M.relate (M.succ n) Q (M.env u)
    (fun s => Indexed M (s 2) (s 0) (s 1)) (dIndexed M 5 0 1)
  have equal {i c t : M.obj} (h : Indexed M u i c) (j : Indexed M u i t) : c = t :=
    (ordered_inj ((map_at U ((indexed_iff _ _ _).mp h)).symm.trans
      (map_at U ((indexed_iff _ _ _).mp j)))).2
  have seq (i) (hi : M.mem i (M.succ n)) : ∃ c, M.mem c Q ∧ Indexed M u i c := by
    obtain ⟨c,hc,ic⟩ := all i (budget_omega_down (M.laws.infinity.1.2 n hn) hi)
    exact ⟨c,((Ar c).mp hc).1,ic⟩
  obtain ⟨Pp,rd⟩ := hr.map (fun i hi => by
    obtain ⟨c,hc,ic⟩ := seq i hi
    exact ⟨c,hc,ic,fun _ _ it => equal it ic⟩)
  refine ⟨r,Pp,equal (rd _ (budget_zero_in_prefix hn)) start,?_⟩
  intro i hi
  have ip := (M.mem_succ n i).mpr (.inl hi)
  have iw := budget_omega_down hn hi
  obtain ⟨c,hc,ic⟩ := all i iw
  have ec : M.app r i = c := equal (rd i ip) ic
  obtain ⟨t,_,it,formula⟩ := next i c iw hc ic
  have et : M.app r (M.succ i) = t := equal (rd _ (budget_succ_in_prefix hn hi)) it
  rw [ec,et]
  exact formula hi

theorem budget_terminal_positive {n Q e p : M.obj} (hn : M.mem n M.omega)
    (nonzero : n ≠ M.empty) (P : BudgetTape M e n Q p) :
    PositiveCode M M.omega M.empty (M.app p n) := by
  rcases M.pred n hn with e|⟨i,_,e⟩
  · exact (nonzero e).elim
  · subst n
    exact (P.next i ((M.mem_succ i i).mpr (.inr rfl))).2.1

theorem budget_tape_one {Q e p : M.obj} (P : BudgetTape M e M.one Q p) :
    M.app p M.one = M.app e M.empty := by
  have h := P.next M.empty ((M.mem_succ M.empty M.empty).mpr (.inr rfl))
  rw [P.initial] at h
  exact budget_zero_step h

end IU16410.DouchaMixed
