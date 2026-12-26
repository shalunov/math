import CohenOrdinaryFilterTruth16410

/-! Infinity for the same Cohen quotient, including the leastness
clause for the check image of ground omega and all quotient sets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000

namespace IU16410.CohenRealization
open IU11121.Forcing ZFCModel BinaryNames
variable {V : ZFCModel.{0}}

def InductiveMembers {X : Type} (mem : X → X → Prop) (a : X) : Prop :=
  (∃ z, mem z a ∧ ∀ w, ¬ mem w z) ∧
  ∀ x, mem x a → ∃ y, mem y a ∧ ∀ w, mem w y ↔ mem w x ∨ w = x

theorem cohen_check_empty_has_no_members (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) (z : g.Domain) :
    ¬ g.mem z (groundQuotientMap cover g V.empty) := by
  intro h
  obtain ⟨u,m,_⟩ := (groundQuotientMap_members cover g _ _).mp h
  exact V.laws.empty_spec u m

theorem cohen_check_succ_members (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) (x : V.obj) (z : g.Domain) :
    g.mem z (groundQuotientMap cover g (V.succ x)) ↔
      g.mem z (groundQuotientMap cover g x) ∨ z = groundQuotientMap cover g x := by
  rw [groundQuotientMap_members cover g (V.succ x) z, groundQuotientMap_members cover g x z]
  constructor
  · rintro ⟨w,h,e⟩
    rcases (V.mem_succ _ _).mp h with m|rfl
    · exact .inl ⟨w,m,e⟩
    · exact .inr e.symm
  · rintro (⟨w,h,e⟩|eq)
    · exact ⟨w,(V.mem_succ _ _).mpr (.inl h),e⟩
    · exact ⟨x,(V.mem_succ _ _).mpr (.inr rfl),eq.symm⟩

theorem cohen_check_omega_is_inductive (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) :
    InductiveMembers g.mem (groundQuotientMap cover g V.omega) := by
  refine ⟨⟨groundQuotientMap cover g V.empty,?_ ,cohen_check_empty_has_no_members cover g⟩,?_⟩
  · exact (groundQuotientMap_mem_iff cover g _ _).mpr V.laws.infinity.1.1
  · intro z hz
    obtain ⟨x,h,rfl⟩ := (groundQuotientMap_members cover g _ _).mp hz
    exact ⟨groundQuotientMap cover g (V.succ x),
      (groundQuotientMap_mem_iff cover g _ _).mpr (V.laws.infinity.1.2 _ h),
      cohen_check_succ_members cover g x⟩

private def Omitted (V : ZFCModel.{0}) (P f p n a : V.obj) : Prop :=
  ∃ u, V.atPair f n u ∧ ∀ q, Below V P q p → ¬ CodeMember V P q u a

private theorem dOmitted (V : ZFCModel.{0}) (P f p n a : Nat) :
    V.D (fun s => Omitted V (s P) (s f) (s p) (s n) (s a)) := by
  unfold Omitted
  apply D.some
  apply D.both (D.atPair V (f+1) (n+1) 0)
  apply D.every
  exact (dBelow V (P+2) 0 (p+2)).imp (dCodeMember V (P+2) 0 1 (a+2)).neg

private theorem below_trans {P p q r : V.obj} (h : Below V P p q)
    (k : Below V P q r) : Below V P p r :=
  ⟨h.1,k.2.1,fun z hz => h.2.2 z (k.2.2 z hz)⟩

private theorem omitted_mono {P f p q n a : V.obj} (h : Omitted V P f p n a)
    (l : Below V P q p) : Omitted V P f q n a := by
  obtain ⟨u,e,h⟩ := h
  exact ⟨u,e,fun r rq => h r (below_trans rq l)⟩

private def NoOmissionBelow (V : ZFCModel.{0}) (P f U p a : V.obj) : Prop :=
  ∀ n, V.mem n U → ∀ q, Below V P q p → ¬ Omitted V P f q n a

private def LeastOmissionAt (V : ZFCModel.{0}) (P f U p a : V.obj) : Prop :=
  ∃ n, V.mem n U ∧ Omitted V P f p n a ∧ ∀ m, V.mem m U → V.mem m n →
    ∀ q, Below V P q p → ¬ Omitted V P f q m a

private theorem dNoOmissionBelow (V : ZFCModel.{0}) (P f U p a : Nat) :
    V.D (fun s => NoOmissionBelow V (s P) (s f) (s U) (s p) (s a)) := by
  unfold NoOmissionBelow
  apply D.every
  apply D.imp (D.atom V 0 (U+1))
  apply D.every
  exact (dBelow V (P+2) 0 (p+2)).imp (dOmitted V (P+2) (f+2) 0 1 (a+2)).neg

private theorem dLeastOmissionAt (V : ZFCModel.{0}) (P f U p a : Nat) :
    V.D (fun s => LeastOmissionAt V (s P) (s f) (s U) (s p) (s a)) := by
  unfold LeastOmissionAt
  apply D.some
  apply D.both (D.atom V 0 (U+1))
  apply D.both (dOmitted V (P+1) (f+1) (p+1) 0 (a+1))
  apply D.every
  apply D.imp (D.atom V 0 (U+2))
  apply D.imp (D.atom V 0 1)
  apply D.every
  exact (dBelow V (P+3) 0 (p+3)).imp (dOmitted V (P+3) (f+3) 0 1 (a+3)).neg

private theorem omega_refine {P f U p a : V.obj} (hp : V.mem p P) :
    ∃ q, Below V P q p ∧
      (NoOmissionBelow V P f U q a ∨ LeastOmissionAt V P f U q a) := by
  have d : V.D (fun s => ∃ q, Below V (s 1) q (s 2) ∧ Omitted V (s 1) (s 3) q (s 0) (s 4)) := by
    apply D.some
    exact (dBelow V 2 0 3).both (dOmitted V 2 4 0 1 5)
  obtain ⟨B,code⟩ := V.cut U (push P (push p (push f (V.env a)))) _ d
  have read (n) : V.mem n B ↔ V.mem n U ∧ ∃ q, Below V P q p ∧ Omitted V P f q n a :=
    code n
  by_cases h : ∃ n, V.mem n B
  · obtain ⟨w,wB⟩ := h
    obtain ⟨n,nB,min⟩ := V.laws.foundation B (fun eq => V.laws.empty_spec _ (eq ▸ wB))
    obtain ⟨nU,q,l,excluded⟩ := (read _).mp nB
    exact ⟨q,l,.inr ⟨n,nU,excluded,fun m mU mn r rq bad =>
      min m mn ((read m).mpr ⟨mU,r,below_trans rq l,bad⟩)⟩⟩
  · exact ⟨p,⟨hp,hp,fun _ e => e⟩,.inl (fun n nU q qp bad =>
      h ⟨n,(read n).mpr ⟨nU,q,qp,bad⟩⟩)⟩

/-- Ground-coded dense alternative: no possible missing check point,
or one forced missing point with no possible missing predecessor.
It uses Foundation inside the ground on the possible omissions. -/
private theorem omega_omission_dense {P f U a : V.obj}
    (hP : ∀ q, V.mem q P ↔ V.AddCondition q) :
    ∃ K, V.Dense K ∧ ∀ q, V.mem q K →
      NoOmissionBelow V P f U q a ∨ LeastOmissionAt V P f U q a := by
  obtain ⟨K,code⟩ := V.cut P (push P (push f (push U (V.env a)))) _
    ((dNoOmissionBelow V 1 2 3 0 4).either (dLeastOmissionAt V 1 2 3 0 4))
  have read (q) : V.mem q K ↔ V.mem q P ∧
      (NoOmissionBelow V P f U q a ∨ LeastOmissionAt V P f U q a) := code q
  refine ⟨K,⟨fun q hq => (hP _).mp ((read _).mp hq).1,?_⟩,fun q hq => ((read q).mp hq).2⟩
  intro p hp
  obtain ⟨q,l,alt⟩ := omega_refine ((hP _).mpr hp)
  exact ⟨q,(read _).mpr ⟨l.1,alt⟩,l.2.2⟩

private def omitFormula : Formula := .imp (.mem 0 1) .bot

private theorem omitted_iff_code {P p n a : V.obj} {C : CheckChart V} (hn : V.mem n C.domain) :
    Omitted V P C.graph p n a ↔
      CodeForces V P (push (V.app C.graph n) (V.env a)) omitFormula p := by
  change (∃ u, V.atPair C.graph n u ∧ ∀ q, Below V P q p → ¬ CodeMember V P q u a) ↔
    (∀ q, Below V P q p → CodeMember V P q (V.app C.graph n) a → ∃ r, Below V P r q ∧ False)
  constructor
  · rintro ⟨u,e,h⟩ q qp qm
    exact (h q qp ((map_at C.coded e) ▸ qm)).elim
  · intro h
    exact ⟨_,(C.coded.2 n hn).2,fun q qp qm => (h q qp qm).choose_spec.2⟩

private theorem omit_seen (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) {P n a : V.obj}
    (hP : ∀ q, V.mem q P ↔ V.AddCondition q) (C : CheckChart V) (hn : V.mem n C.domain) :
    (¬ g.mem (groundQuotientMap cover g n) (g.name a)) ↔
      ∃ q, F.holds q ∧ Omitted V P C.graph q n a := by
  rw [groundQuotientMap_agrees cover g C hn]
  exact (truth_by_code cover hP g omitFormula (push (V.app C.graph n) (V.env a))).trans
    (exists_congr fun _ => and_congr_right fun _ => (omitted_iff_code hn).symm)

private theorem all_unomitted (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) {P p n a : V.obj}
    (hP : ∀ q, V.mem q P ↔ V.AddCondition q) (C : CheckChart V)
    (hn : V.mem n C.domain) (pF : F.holds p)
    (ok : ∀ q, Below V P q p → ¬ Omitted V P C.graph q n a) :
    g.mem (groundQuotientMap cover g n) (g.name a) := by
  by_contra h
  obtain ⟨q,qF,excluded⟩ := (omit_seen cover g hP C hn).mp h
  obtain ⟨r,rF,rp,rq⟩ := F.directed p q pF qF
  have rP := (hP _).mpr (F.condition _ rF)
  exact ok r ⟨rP,(hP _).mpr (F.condition _ pF),rp⟩
    (omitted_mono excluded ⟨rP,(hP _).mpr (F.condition _ qF),rq⟩)

/-- The check image of the actual ground omega is contained in every
inductive set of this quotient, including those not checked names. -/
theorem cohen_check_omega_least (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) (b : g.Domain)
    (ind : InductiveMembers g.mem b) :
    ∀ z, g.mem z (groundQuotientMap cover g V.omega) → g.mem z b := by
  revert ind
  refine Quotient.inductionOn b ?_
  intro a ind z hz
  obtain ⟨n,nw,rfl⟩ := (groundQuotientMap_members cover g V.omega z).mp hz
  obtain ⟨A,hA,wA⟩ := cover V.omega
  obtain ⟨C,eq⟩ := check_chart_exists V A hA
  have ow : V.mem V.omega C.domain := eq.symm ▸ wA
  let hh : V.sub V.omega C.domain := C.transitive V.omega ow
  obtain ⟨P,hP⟩ := V.poset
  obtain ⟨K,dense,alt⟩ := omega_omission_dense (f := C.graph) (U := V.omega) (a := a) hP
  obtain ⟨p,pK,pF⟩ := F.meets K dense
  rcases alt p pK with clear|⟨m,mw,missing,min⟩
  · exact all_unomitted cover g hP C (hh _ nw) pF (clear n nw)
  · have miss := (omit_seen cover g hP C (hh _ mw)).mpr ⟨p,pF,missing⟩
    exfalso
    rcases V.pred m mw with rfl|⟨k,kw,rfl⟩
    · obtain ⟨u,ua,empty⟩ := ind.1
      have e : u = groundQuotientMap cover g V.empty :=
        (cohen_quotient_extensional cover g _ _).mp (fun x =>
          ⟨fun q => (empty x q).elim,fun q => (cohen_check_empty_has_no_members cover g x q).elim⟩)
      exact miss (e ▸ ua)
    · have km := (V.mem_succ k k).mpr (.inr rfl)
      have ka := all_unomitted cover g hP C (hh _ kw) pF (min k kw km)
      obtain ⟨u,ua,succ⟩ := ind.2 _ ka
      have e : u = groundQuotientMap cover g (V.succ k) :=
        (cohen_quotient_extensional cover g _ _).mp (fun x =>
          (succ x).trans (cohen_check_succ_members cover g k x).symm)
      exact miss (e ▸ ua)

private def ExistsCode (p : Formula) := Syntax.ex p

private theorem exists_interp {X : Type} (mem : X → X → Prop) (s : Nat → X) (p : Formula) :
    (ExistsCode p).holds mem s ↔ ∃ x, p.holds mem (push x s) := by
  change (¬ ∀ x, ¬ p.holds mem (push x s)) ↔ _
  simp only [not_forall,not_not]

private theorem both_interp {X : Type} (mem : X → X → Prop) (s : Nat → X) (p q : Formula) :
    (Syntax.both p q).holds mem s ↔ p.holds mem s ∧ q.holds mem s := by
  change (¬ (p.holds mem s → ¬ q.holds mem s)) ↔ _
  simp only [not_imp,not_not]

private theorem either_interp {X : Type} (mem : X → X → Prop) (s : Nat → X) (p q : Formula) :
    (Syntax.either p q).holds mem s ↔ p.holds mem s ∨ q.holds mem s := by
  change ((¬ p.holds mem s) → q.holds mem s) ↔ _
  rw [imp_iff_not_or,not_not]

private theorem iff_interp {X : Type} (mem : X → X → Prop) (s : Nat → X) (p q : Formula) :
    (Syntax.iffF p q).holds mem s ↔ (p.holds mem s ↔ q.holds mem s) := by
  rw [Syntax.iffF,both_interp,Formula.holds,Formula.holds]
  exact iff_iff_implies_and_implies.symm

def inductiveFormula : Formula :=
  Syntax.both (ExistsCode (Syntax.both (.mem 0 1) (.all (.imp (.mem 0 1) .bot))))
    (.all (.imp (.mem 0 1) (ExistsCode (Syntax.both (.mem 0 2)
      (.all (Syntax.iffF (.mem 0 1) (Syntax.either (.mem 0 2) (.eq 0 2))))))))

theorem inductive_formula_correct {X : Type} (mem : X → X → Prop) (s : Nat → X) :
    inductiveFormula.holds mem s ↔ InductiveMembers mem (s 0) := by
  simp only [inductiveFormula,exists_interp,both_interp,iff_interp,either_interp,Formula.holds,push,
    InductiveMembers]

/-- The ordinary Infinity sentence and the strengthened least-inductive
sentence are closed formulas of the original membership syntax. -/
def infinitySentence : Formula := ExistsCode inductiveFormula
def leastInfinitySentence : Formula :=
  ExistsCode (Syntax.both inductiveFormula (.all (.imp inductiveFormula (Syntax.subset 1 0))))

theorem cohen_infinity_sentence (cover : TransitiveCover V) (F : GenericFilter V) :
    let g := ordinary_cohen_filter_is_truth_ready cover F
    ∀ s : Nat → g.Domain, infinitySentence.holds g.mem s := by
  let g := ordinary_cohen_filter_is_truth_ready cover F
  change ∀ s : Nat → g.Domain, infinitySentence.holds g.mem s
  intro s
  exact (exists_interp _ _ _).mpr ⟨groundQuotientMap cover g V.omega,
    (inductive_formula_correct _ _).mpr (cohen_check_omega_is_inductive cover g)⟩

theorem cohen_least_infinity_sentence (cover : TransitiveCover V) (F : GenericFilter V) :
    let g := ordinary_cohen_filter_is_truth_ready cover F
    ∀ s : Nat → g.Domain, leastInfinitySentence.holds g.mem s := by
  let g := ordinary_cohen_filter_is_truth_ready cover F
  change ∀ s : Nat → g.Domain, leastInfinitySentence.holds g.mem s
  intro s
  apply (exists_interp _ _ _).mpr
  refine ⟨groundQuotientMap cover g V.omega,(both_interp _ _ _ _).mpr ⟨
    (inductive_formula_correct _ _).mpr (cohen_check_omega_is_inductive cover g),?_⟩⟩
  intro b h
  exact cohen_check_omega_least cover g b ((inductive_formula_correct _ _).mp h)

end IU16410.CohenRealization

#print axioms IU16410.CohenRealization.cohen_check_empty_has_no_members
#print axioms IU16410.CohenRealization.cohen_check_succ_members
#print axioms IU16410.CohenRealization.cohen_check_omega_is_inductive
#print axioms IU16410.CohenRealization.cohen_check_omega_least
#print axioms IU16410.CohenRealization.inductive_formula_correct
#print axioms IU16410.CohenRealization.cohen_infinity_sentence
#print axioms IU16410.CohenRealization.cohen_least_infinity_sentence
