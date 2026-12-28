import IU4101InternalBorelTruth
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101CodedForce
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def Trigger (E T X n p : V) : Prop := val T n p ∨ ∃ j : V, val E n j ∧ val X j p

def TriggerF (E T X n p : Nat) : IU4102.F :=
  alt (valF T n p) (ex (both (valF (E+1) (n+1) 0) (valF (X+1) 0 (p+1))))

theorem triggerS (env : Nat → V) (E T X n p : Nat) :
    sat (TriggerF E T X n p) env ↔ Trigger (env E) (env T) (env X) (env n) (env p) := by
  simp only [TriggerF,Trigger,orS,exS,andS,valS,push]

def Dense (P G D : V) : Prop :=
  ∀ p : V, p ∈ P → ∃ q : V, q ∈ P ∧ Below G q p ∧ q ∈ D

def DirectedFilter (P G F : V) : Prop :=
  sub F P ∧ ∀ p q : V, p ∈ F → q ∈ F →
    ∃ r : V, r ∈ F ∧ Below G r p ∧ Below G r q

theorem nor_downward {P G E T X n p q : V} (fr : Frame P G)
    (hp : NorTruth P G E T X n p) (hq : q ∈ P) (qp : Below G q p) :
    NorTruth P G E T X n q :=
  ⟨hq,fun r hr rq => hp.2 r hr (fr.2 r q p hr hq hp.1 rq qp)⟩

theorem node_decision_dense (H : ZF V) {P G w E T X n : V}
    (fr : Frame P G)
    (ev : ∀ n : V, n ∈ w → ∀ p : V, val X n p ↔ NorTruth P G E T X n p)
    (nw : n ∈ w) :
    ∃ D : V, Dense P G D ∧ ∀ p : V, p ∈ D ↔ p ∈ P ∧
      (val X n p ∨ Trigger E T X n p) := by
  classical
  obtain ⟨D,hD⟩ := sep H P (fun p => val X n p ∨ Trigger E T X n p)
    (alt (valF 1 4 0) (TriggerF 2 3 1 4 0))
    (push X (push E (push T fun _ => n)))
    (by intros; simp only [orS,valS,triggerS,push])
  refine ⟨D,?_ ,hD⟩
  intro p pp
  by_cases px : val X n p
  · exact ⟨p,pp,fr.1 p pp,(hD p).mpr ⟨pp,.inl px⟩⟩
  · apply Classical.byContradiction
    intro fail
    exact px ((ev n nw p).mpr ⟨pp,fun q qp qle qtr =>
      fail ⟨q,qp,qle,(hD q).mpr ⟨qp,.inr qtr⟩⟩⟩)

theorem filter_eval (H : ZF V) {P G w E T X F : V}
    (fr : Frame P G) (typ : IU4101.Matrix w E) (filter : DirectedFilter P G F)
    (ev : ∀ n : V, n ∈ w → ∀ p : V, val X n p ↔ NorTruth P G E T X n p)
    (atomDown : ∀ n p q : V, n ∈ w → p ∈ P → q ∈ P →
      Below G q p → val T n p → val T n q)
    (meet : ∀ D : V, Dense P G D → ∃ p : V, p ∈ F ∧ p ∈ D) :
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
    obtain ⟨D,dd,hD⟩ := node_decision_dense H fr ev nw
    obtain ⟨p,pF,pD⟩ := meet D dd
    rcases ((hD p).mp pD).2 with px|pt|⟨j,nj,jp⟩
    · exact (hS n).mpr ⟨nw,p,pF,px⟩
    · exact (nb ((hB n).mpr ⟨nw,p,pF,pt⟩)).elim
    · exact (nchild ⟨j,nj,(hS j).mpr ⟨(IU4101.matrixType typ nj).2,p,pF,jp⟩⟩).elim

end IU4101CodedForce
