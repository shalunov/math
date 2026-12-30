import SharpActualEMTicketFrames
import SharpActualEMBoundedHistory

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A a b F G H I : V.obj}

/-- The two set graphs F and H record the marked levels and order graphs.
An empty predecessor gives the singleton with empty order. At zero
and at limits take just the union of the earlier restricted edges.
There is no coherence condition between different stages or histories. -/
structure SharpEMTicketHistory (V : ZFCModel.{0}) (A a F H : V.obj) : Prop where
  levels : relativeHistory V (sharpMarkedDefBase V A) a F
  orders : ∃ X, V.Map H (V.succ a) X
  first : ∀ n, V.mem n (V.succ a) → ∀ j, V.mem j n → n = V.succ j →
    V.app F j = V.empty → ∀ x y, ¬ V.atPair (V.app H n) x y
  next : ∀ n, V.mem n (V.succ a) → ∀ j, V.mem j n → n = V.succ j →
    V.app F j ≠ V.empty → ∃ B Eval P K Q,
      SharpEMLiteralTicketBank V (V.app F j) A (V.app F n) (V.app H j) B Eval P ∧
      SharpEMTicketStep V (V.app F j) (V.app F n) (V.app H j) B Eval P K Q (V.app H n)
  limit : ∀ n, V.mem n (V.succ a) → (¬ ∃ j, V.mem j n ∧ n = V.succ j) →
    ∀ x y, V.atPair (V.app H n) x y ↔
      ∃ j, V.mem j n ∧ V.mem x (V.app F j) ∧ V.mem y (V.app F j) ∧ V.atPair (V.app H j) x y

theorem sharp_actual_em_ticket_successor_coherent
    {U W W' R R' B B' E E' P P' K K' Q Q' S S' : V.obj}
    (left : SharpEMLiteralTicketBank V U A W R B E P)
    (step : SharpEMTicketStep V U W R B E P K Q S)
    (right : SharpEMLiteralTicketBank V U A W' R' B' E' P')
    (step' : SharpEMTicketStep V U W' R' B' E' P' K' Q' S')
    (prior : ∀ x y, V.mem x U → V.mem y U → (V.atPair R x y ↔ V.atPair R' x y)) :
    B = B' ∧ W = W' ∧ E = E' ∧
      (∀ i j, V.atPair P i j ↔ V.atPair P' i j) ∧ K = K' ∧ Q = Q' ∧ S = S' := by
  obtain ⟨_,_,ord⟩ := left.compare
  obtain ⟨_,_,ord'⟩ := right.compare
  obtain ⟨T,_,syn,full,read⟩ := left.literal
  obtain ⟨T',_,syn',full',read'⟩ := right.literal
  have agree := sharp_actual_em_ticket_frame_values syn syn' full full'
  obtain ⟨be,we,evale,_,rest⟩ := sharp_actual_em_r3_ticket_coherence step step'
    left.map left.onto right.map right.onto read read' agree ord ord' prior
  exact ⟨be,we,evale,rest⟩

/-- On the common domain the levels are identical and every order edge
agrees. The disagreement set quantifies only over internal objects and
the two order graphs. The external bank certificates are used solely to
rule out a least disagreement at a successor. -/
theorem sharp_actual_em_ticket_history_coherent
    (oa : V.Ordinal a) (ob : V.Ordinal b)
    (left : SharpEMTicketHistory V A a F H) (right : SharpEMTicketHistory V A b G I) :
    ∀ i, V.mem i (V.succ a) → V.mem i (V.succ b) →
      V.app F i = V.app G i ∧
        ∀ x y, V.atPair (V.app H i) x y ↔ V.atPair (V.app I i) x y := by
  have levels := relative_history_coherent oa ob (fun U W Z h k => by
    obtain ⟨_,_,one⟩ := sharp_marked_def_base_exists_unique V A U
    exact (one W h).trans (one Z k).symm) left.levels right.levels
  have sa := sharp_em_succ_ordinal oa
  have sb := sharp_em_succ_ordinal ob
  obtain ⟨_,mh⟩ := left.orders
  obtain ⟨_,mi⟩ := right.orders
  obtain ⟨D,read⟩ := V.cut (V.succ a) (push (V.succ b) (push H (V.env I)))
    (fun s => V.mem (s 0) (s 1) ∧ ∃ R S x y,
      V.atPair (s 2) (s 0) R ∧ V.atPair (s 3) (s 0) S ∧
      ¬ (V.atPair R x y ↔ V.atPair S x y)) (by int16410)
  change ∀ i, V.mem i D ↔ V.mem i (V.succ a) ∧ V.mem i (V.succ b) ∧
    ∃ R S x y, V.atPair H i R ∧ V.atPair I i S ∧
      ¬ (V.atPair R x y ↔ V.atPair S x y) at read
  intro i ia ib
  refine ⟨levels i ia ib,?_⟩
  intro u v
  apply Classical.byContradiction
  intro disagree
  have bad := (read i).mpr ⟨ia,ib,_,_,u,v,(mh.2 i ia).2,(mi.2 i ib).2,disagree⟩
  obtain ⟨n,nd,minimal⟩ := V.laws.foundation D (nonempty_set bad)
  obtain ⟨na,nb,R,S,x,y,r,s,ne⟩ := (read n).mp nd
  rw [← map_at mh r,← map_at mi s] at ne
  have prior (j : V.obj) (jn : V.mem j n) (x y : V.obj) :
      V.atPair (V.app H j) x y ↔ V.atPair (V.app I j) x y := by
    have ja := sa.1 _ na _ jn
    have jb := sb.1 _ nb _ jn
    exact Classical.byContradiction fun no => minimal _ jn ((read _).mpr
      ⟨ja,jb,_,_,x,y,(mh.2 _ ja).2,(mi.2 _ jb).2,no⟩)
  apply ne
  by_cases succ : ∃ j, V.mem j n ∧ n = V.succ j
  · obtain ⟨j,jn,e⟩ := succ
    have eq := levels j (sa.1 _ na _ jn) (sb.1 _ nb _ jn)
    by_cases emp : V.app F j = V.empty
    · exact iff_of_false (left.first n na j jn e emp _ _)
        (right.first n nb j jn e (eq.symm.trans emp) _ _)
    obtain ⟨_,_,_,_,_,bank,step⟩ := left.next n na j jn e emp
    obtain ⟨_,_,_,_,_,bank',step'⟩ := right.next n nb j jn e (fun h => emp (eq.trans h))
    rw [← eq] at bank' step'
    obtain ⟨_,_,_,_,_,_,same⟩ := sharp_actual_em_ticket_successor_coherent
      bank step bank' step' (fun x y _ _ => prior j jn x y)
    rw [same]
  · rw [left.limit _ na succ,right.limit _ nb succ]
    refine exists_congr fun j => and_congr_right fun jn => ?_
    rw [levels j (sa.1 _ na _ jn) (sb.1 _ nb _ jn),prior j jn]

private def emTicketInitialAt (V : ZFCModel.{0}) (F H n : V.obj) : Prop :=
  ∀ W S, V.atPair F n W → V.atPair H n S →
    ∀ i U R, V.mem i n → V.atPair F i U → V.atPair H i R →
      ∀ x y, V.mem x U → V.mem y W →
        (V.atPair S x y ↔ ¬ V.mem y U ∨ V.atPair R x y)

/-- Initiality follows by internal induction through one history. No order
law at a limit or across different stages is required as a hypothesis. -/
theorem sharp_actual_em_ticket_history_initial
    (oa : V.Ordinal a) (run : SharpEMTicketHistory V A a F H) :
    ∀ n, V.mem n (V.succ a) → ∀ i, V.mem i (V.succ n) →
      V.sub (V.app F i) (V.app F n) ∧ ∀ x y, V.mem x (V.app F i) → V.mem y (V.app F n) →
        (V.atPair (V.app H n) x y ↔ ¬ V.mem y (V.app F i) ∨ V.atPair (V.app H i) x y) := by
  have sa := sharp_em_succ_ordinal oa
  have stages := sharp_actual_em_history_stages oa run.levels
  obtain ⟨_,_,rfl,mf,rule⟩ := run.levels
  obtain ⟨_,mh⟩ := run.orders
  have sub (n i : V.obj) (na : V.mem n (V.succ a)) (hin : V.mem i n) :
      V.sub (V.app F i) (V.app F n) :=
    (stages _ na _ (mf.2 _ na).2).2.1 _ _ hin (mf.2 _ (sa.1 _ na _ hin)).2
  obtain ⟨D,read⟩ := V.cut (V.succ a) (push F (V.env H))
    (fun s => ¬ emTicketInitialAt V (s 1) (s 2) (s 0))
    (by unfold emTicketInitialAt; int16410)
  change ∀ n, V.mem n D ↔ V.mem n (V.succ a) ∧ ¬ emTicketInitialAt V F H n at read
  have good (t : V.obj) (ta : V.mem t (V.succ a)) : emTicketInitialAt V F H t := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨n,nd,minimal⟩ := V.laws.foundation D (nonempty_set ((read _).mpr ⟨ta,bad⟩))
    obtain ⟨na,no⟩ := (read n).mp nd
    have on := ord_mem sa na
    have ih (j : V.obj) (jn : V.mem j n) (i : V.obj) (ij : V.mem i j) :
        ∀ x y, V.mem x (V.app F i) → V.mem y (V.app F j) →
          (V.atPair (V.app H j) x y ↔ ¬ V.mem y (V.app F i) ∨ V.atPair (V.app H i) x y) := by
      have ja := sa.1 _ na _ jn
      have ia := sa.1 _ ja _ ij
      have earlier : emTicketInitialAt V F H j :=
        Classical.byContradiction fun k => minimal j jn ((read j).mpr ⟨ja,k⟩)
      exact earlier _ _ (mf.2 _ ja).2 (mh.2 _ ja).2 i _ _ ij (mf.2 _ ia).2 (mh.2 _ ia).2
    apply no
    intro W S w s i U R hin u r x y xu yw
    rw [← map_at mf u] at xu
    rw [← map_at mf w] at yw
    rw [← map_at mh s,← map_at mf u,← map_at mh r]
    by_cases succ : ∃ j, V.mem j n ∧ n = V.succ j
    · obtain ⟨j,jn,e⟩ := succ
      have ja := sa.1 _ na _ jn
      have le := (V.mem_succ _ _).mp (show V.mem i (V.succ j) from e ▸ hin)
      have small : V.sub (V.app F i) (V.app F j) :=
        le.elim (sub _ _ ja) (fun eq => by rw [eq]; exact fun _ h => h)
      have xj := small x xu
      have non : V.app F j ≠ V.empty := nonempty_set xj
      obtain ⟨_,_,_,_,_,_,step⟩ := run.next _ na _ jn e non
      obtain ⟨old,first,_⟩ := sharp_actual_em_ticket_strata (sub _ _ na jn) step
      by_cases yj : V.mem y (V.app F j)
      · rw [old _ _ xj yj]
        rcases le with ij|rfl
        · exact ih _ jn _ ij _ _ xu yj
        · simp [yj]
      · exact iff_of_true (first _ _ xj yw yj) (.inl (fun yu => yj (small _ yu)))
    · rw [run.limit n na succ]
      constructor
      · rintro ⟨j,jn,xj,yj,xy⟩
        rcases on.2.2 _ _ hin jn with eq|ij|ji
        · subst j
          exact .inr xy
        · exact (ih _ jn _ ij _ _ xu yj).mp xy
        · have yi := sub _ _ (sa.1 _ na _ hin) ji _ yj
          exact .inr ((ih _ hin _ ji _ _ xj yi).mpr (.inr xy))
      · intro edge
        by_cases yi : V.mem y (V.app F i)
        · exact ⟨i,hin,xu,yi,edge.resolve_left (fun no => no yi)⟩
        obtain ⟨j,Y,jn,jy,yy⟩ := ((rule _ _ (mf.2 _ na).2).2 succ _).mp yw
        rw [← map_at mf jy] at yy
        have ja := sa.1 _ na _ jn
        rcases on.2.2 _ _ hin jn with eq|ij|ji
        · subst j
          exact (yi yy).elim
        · exact ⟨j,jn,sub _ _ ja ij _ xu,yy,(ih _ jn _ ij _ _ xu yy).mpr edge⟩
        · exact (yi (sub _ _ (sa.1 _ na _ hin) ji _ yy)).elim
  intro n na i le
  rcases (V.mem_succ _ _).mp le with hin|rfl
  · have ia := sa.1 _ na _ hin
    exact ⟨sub _ _ na hin,good n na _ _ (mf.2 _ na).2 (mh.2 _ na).2 i _ _ hin
      (mf.2 _ ia).2 (mh.2 _ ia).2⟩
  · exact ⟨fun _ h => h,fun x y _ hy => by simp [hy]⟩

/-- The orders at two possibly unequal caps agree on every common
level. In each cap the common level precedes its full complement. -/
theorem sharp_actual_em_ticket_cap_consistency
    (oa : V.Ordinal a) (ob : V.Ordinal b)
    (left : SharpEMTicketHistory V A a F H) (right : SharpEMTicketHistory V A b G I) :
    ∀ i, V.mem i (V.succ a) → V.mem i (V.succ b) →
      V.app F i = V.app G i ∧
      V.sub (V.app F i) (V.app F a) ∧ V.sub (V.app F i) (V.app G b) ∧
      (∀ x y, V.mem x (V.app F i) → V.mem y (V.app F i) →
        (V.atPair (V.app H a) x y ↔ V.atPair (V.app I b) x y)) ∧
      (∀ x y, V.mem x (V.app F i) → V.mem y (V.app F a) → ¬ V.mem y (V.app F i) →
        V.atPair (V.app H a) x y) ∧
      (∀ x y, V.mem x (V.app F i) → V.mem y (V.app G b) → ¬ V.mem y (V.app F i) →
        V.atPair (V.app I b) x y) := by
  intro i ia ib
  obtain ⟨eq,edge⟩ := sharp_actual_em_ticket_history_coherent oa ob left right i ia ib
  obtain ⟨sa,ea⟩ := sharp_actual_em_ticket_history_initial oa left a
    ((V.mem_succ _ _).mpr (.inr rfl)) i ia
  obtain ⟨sb,eb⟩ := sharp_actual_em_ticket_history_initial ob right b
    ((V.mem_succ _ _).mpr (.inr rfl)) i ib
  rw [← eq] at sb eb
  refine ⟨eq,sa,sb,?_,fun x y hx hy no => (ea _ _ hx hy).mpr (.inl no),
    fun x y hx hy no => (eb _ _ hx hy).mpr (.inl no)⟩
  intro x y hx hy
  rw [ea _ _ hx (sa _ hy),eb _ _ hx (sb _ hy),edge x y]

end IU13B2.Dyadic.InternalTree.Loom
