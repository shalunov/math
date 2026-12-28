import IU4101InternalCountableFilter
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101CodedForce
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def DecisionSet (P E T X n D : V) : Prop :=
  ∀ p : V, p ∈ D ↔ p ∈ P ∧ (val X n p ∨ Trigger E T X n p)

def decisionSetF (P E T X n D : Nat) : IU4102.F :=
  .all (iffF (.mem 0 (D+1)) (both (.mem 0 (P+1))
    (alt (valF (X+1) (n+1) 0) (TriggerF (E+1) (T+1) (X+1) (n+1) 0))))

theorem decisionSetS (s : Nat → V) (P E T X n D : Nat) :
    sat (decisionSetF P E T X n D) s ↔ DecisionSet (s P) (s E) (s T) (s X) (s n) (s D) := by
  simp only [decisionSetF,DecisionSet,iffS,andS,orS,valS,triggerS,sat,push]

theorem decision_schedule (H : ZF V) {P G w E T X : V}
    (fr : Frame P G)
    (ev : ∀ n : V, n ∈ w → ∀ p : V, val X n p ↔ NorTruth P G E T X n p) :
    ∃ D : V, fam D (el w) ∧ ∀ n d : V, val D n d →
      Dense P G d ∧ DecisionSet P E T X n d := by
  obtain ⟨D,hd,at'⟩ := makeGraph (A := el w) (B := fun _ => True) H
    ⟨w,fun _ => Iff.rfl⟩ (DecisionSet P E T X)
    (ex (both (pairF 1 2 0) (decisionSetF 3 4 5 6 2 0)))
    (push P (push E (push T fun _ => X)))
    (by intros; simp only [exS,andS,pairS,decisionSetS,push])
    (fun _ _ _ _ => trivial) (by
      intro n nw
      obtain ⟨d,_,v⟩ := node_decision_dense H fr ev nw
      exact ⟨d,fun z => ⟨fun q => ext H fun p => (q p).trans (v p).symm,
        fun e => e.symm ▸ v⟩⟩)
  refine ⟨D,hd,fun n d v => ?_⟩
  obtain ⟨nw,dv⟩ := (at' n d).mp v
  obtain ⟨d',de,d'r⟩ := node_decision_dense H fr ev nw
  have e := ext H fun p => (d'r p).trans (dv p).symm
  exact ⟨e ▸ de,dv⟩

theorem decision_filter (H : ZF V) (ac : IU4101.ChoiceInside V)
    {P G w E T X p₀ : V} (hw : omega w) (fr : Frame P G) (hp : p₀ ∈ P)
    (ev : ∀ n : V, n ∈ w → ∀ p : V, val X n p ↔ NorTruth P G E T X n p) :
    ∃ F : V, DirectedFilter P G F ∧ p₀ ∈ F ∧ ∀ n : V, n ∈ w →
      ∃ p, p ∈ F ∧ (val X n p ∨ Trigger E T X n p) := by
  obtain ⟨D,dg,dr⟩ := decision_schedule H fr ev
  obtain ⟨F,fil,hp₀,hit⟩ := countable_filter H ac hw fr hp dg
    (fun n d vd => (dr n d vd).1)
  refine ⟨F,fil,hp₀,fun n nw => ?_⟩
  obtain ⟨d,nd⟩ := total dg nw
  obtain ⟨p,pf,pd⟩ := hit n d nd
  exact ⟨p,pf,(((dr n d nd).2 p).mp pd).2⟩

theorem filter_eval_scheduled (H : ZF V) {P G w E T X F : V}
    (fr : Frame P G) (typ : IU4101.Matrix w E) (filter : DirectedFilter P G F)
    (ev : ∀ n : V, n ∈ w → ∀ p : V, val X n p ↔ NorTruth P G E T X n p)
    (atomDown : ∀ n p q : V, n ∈ w → p ∈ P → q ∈ P →
      Below G q p → val T n p → val T n q)
    (meet : ∀ n : V, n ∈ w → ∃ p : V, p ∈ F ∧ (val X n p ∨ Trigger E T X n p)) :
    ∃ B S : V, (∀ n : V, n ∈ B ↔ n ∈ w ∧ ∃ p, p ∈ F ∧ val T n p) ∧
      (∀ n : V, n ∈ S ↔ n ∈ w ∧ ∃ p, p ∈ F ∧ val X n p) ∧
      (∀ n : V, n ∈ w → (n ∈ S ↔ n ∉ B ∧ ¬ ∃ j : V, val E n j ∧ j ∈ S)) := by
  obtain ⟨B,hB⟩ := sep H w (fun n => ∃ p, p ∈ F ∧ val T n p)
    (ex (both (.mem 0 2) (valF 3 1 0))) (push F fun _ => T)
    (by intros; simp only [exS,andS,valS,sat,push])
  obtain ⟨S,hS⟩ := sep H w (fun n => ∃ p, p ∈ F ∧ val X n p)
    (ex (both (.mem 0 2) (valF 3 1 0))) (push F fun _ => X)
    (by intros; simp only [exS,andS,valS,sat,push])
  refine ⟨B,S,hB,hS,?_⟩
  have xd (n p q : V) (nw : n ∈ w) (qp : q ∈ P) (le' : Below G q p)
      (px : val X n p) : val X n q :=
    (ev n nw q).mpr (nor_downward fr ((ev n nw p).mp px) qp le')
  intro n nw
  constructor
  · intro sn
    obtain ⟨_,p,pF,px⟩ := (hS n).mp sn
    have pn := (ev n nw p).mp px
    constructor
    · intro bn
      obtain ⟨_,q,qF,qt⟩ := (hB n).mp bn
      obtain ⟨r,rf,rp,rq⟩ := filter.2 p q pF qF
      have rP := filter.1 r rf
      exact pn.2 r rP rp (.inl (atomDown n q r nw (filter.1 q qF) rP rq qt))
    · rintro ⟨j,nj,sj⟩
      obtain ⟨jw,q,qF,qx⟩ := (hS j).mp sj
      obtain ⟨r,rf,rp,rq⟩ := filter.2 p q pF qF
      have rP := filter.1 r rf
      exact pn.2 r rP rp (.inr ⟨j,nj,xd j q r jw rP rq qx⟩)
  · rintro ⟨nb,nchild⟩
    obtain ⟨p,pF,pD⟩ := meet n nw
    rcases pD with px|pt|⟨j,nj,jp⟩
    · exact (hS n).mpr ⟨nw,p,pF,px⟩
    · exact (nb ((hB n).mpr ⟨nw,p,pF,pt⟩)).elim
    · exact (nchild ⟨j,nj,(hS j).mpr ⟨(IU4101.matrixType typ nj).2,p,pF,jp⟩⟩).elim


/-- A real ground-model trace through a prescribed Boolean condition.
The internally enumerated decisions suffice; no filter meeting all
ground-model dense sets is asserted. -/
theorem ground_trace_through_condition (H : ZF V) (ac : IU4101.ChoiceInside V)
    {P G w E T X p₀ : V} (hw : omega w) (fr : Frame P G) (hp : p₀ ∈ P)
    (typ : IU4101.Matrix w E)
    (ev : ∀ n : V, n ∈ w → ∀ p : V, val X n p ↔ NorTruth P G E T X n p)
    (atomDown : ∀ n p q : V, n ∈ w → p ∈ P → q ∈ P →
      Below G q p → val T n p → val T n q) :
    ∃ F B S : V, DirectedFilter P G F ∧ p₀ ∈ F ∧
      (∀ n : V, n ∈ B ↔ n ∈ w ∧ ∃ p, p ∈ F ∧ val T n p) ∧
      (∀ n : V, n ∈ S ↔ n ∈ w ∧ ∃ p, p ∈ F ∧ val X n p) ∧
      (∀ n : V, n ∈ w → (n ∈ S ↔ n ∉ B ∧ ¬ ∃ j : V, val E n j ∧ j ∈ S)) ∧
      (∀ n : V, n ∈ w → (val X n p₀ → n ∈ S) ∧ (Trigger E T X n p₀ → n ∉ S)) := by
  obtain ⟨F,fil,pf,dec⟩ := decision_filter H ac hw fr hp ev
  obtain ⟨B,S,hB,hS,eq⟩ := filter_eval_scheduled H fr typ fil ev atomDown dec
  refine ⟨F,B,S,fil,pf,hB,hS,eq,fun n nw => ⟨fun x => (hS n).mpr ⟨nw,p₀,pf,x⟩,?_⟩⟩
  intro trig sn
  obtain ⟨negative,child⟩ := (eq n nw).mp sn
  rcases trig with atom|⟨j,e,childTrue⟩
  · exact negative ((hB n).mpr ⟨nw,p₀,pf,atom⟩)
  · exact child ⟨j,e,(hS j).mpr ⟨(IU4101.matrixType typ e).2,p₀,pf,childTrue⟩⟩

end IU4101CodedForce
