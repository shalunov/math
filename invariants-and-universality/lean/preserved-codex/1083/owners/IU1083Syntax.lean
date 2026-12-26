import IU1083Statement

/-! Compositional first-order definability over a transitive ground.
All witnesses below are formulas of the pure language of membership. -/
noncomputable section
namespace IU1083

open IU1082 IUActualGroundForcing ZFSet MeasureTheory PiNat
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical

variable {M N : Z} {c d : Cantor}

namespace FO

abbrev Env (n : ℕ) := Fin n → Z
def In {n : ℕ} (M : Z) (e : Env n) := ∀ i, e i ∈ M

variable {n : ℕ} {e : Env n}

theorem In.push (h : In M e) {x} (hx : x ∈ M) : In M (Fin.cons x e : Env (n+1)) := by
  intro i
  cases i using Fin.cases with
  | zero => exact hx
  | succ j => simpa using h j

def D {n : ℕ} (p : Z → Env n → Prop) : Prop :=
  ∃ φ : Form n, ∀ M, Base M → ∀ e, In M e → (sat M φ e ↔ p M e)

namespace D

variable {p q : Z → Env n → Prop}

theorem congr (h : D p) (k : ∀ M, Base M → ∀ e, In M e → (p M e ↔ q M e)) : D q := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ, fun M B e he => (hφ M B e he).trans (k M B e he)⟩

theorem mem (i j : Fin n) : D (fun _ e => e i ∈ e j) := ⟨.mem i j,by simp [sat]⟩

theorem eq (i j : Fin n) : D (fun _ e => e i = e j) := ⟨.eq i j,by simp [sat]⟩

theorem conj (hp : D p) (hq : D q) : D (fun M e => p M e ∧ q M e) := by
  obtain ⟨a,h⟩ := hp
  obtain ⟨b,k⟩ := hq
  exact ⟨.conj a b,fun M B e he => by rw [sat,h M B e he,k M B e he]⟩

theorem neg (hp : D p) : D (fun M e => ¬p M e) := by
  obtain ⟨a,h⟩ := hp
  exact ⟨.neg a,fun M B e he => by rw [sat,h M B e he]⟩

theorem imp (hp : D p) (hq : D q) : D (fun M e => p M e → q M e) :=
  (hp.conj hq.neg).neg.congr (by simp)

theorem disj (hp : D p) (hq : D q) : D (fun M e => p M e ∨ q M e) :=
  (hp.neg.imp hq).congr (by intro _ _ e _; tauto)

theorem iff (hp : D p) (hq : D q) : D (fun M e => p M e ↔ q M e) :=
  ((hp.imp hq).conj (hq.imp hp)).congr (by intro _ _ e _; exact iff_iff_implies_and_implies.symm)

theorem ex {r : Z → Env n → Z → Prop}
    (h : D (fun (M : Z) (e : Env (n+1)) => r M (Fin.tail e) (e 0))) :
    D (fun M e => ∃ x ∈ M, r M e x) := by
  obtain ⟨a,k⟩ := h
  refine ⟨.ex a,fun M B e he => ?_⟩
  rw [sat]
  exact exists_congr fun x => and_congr_right fun hx => by simpa using k M B _ (he.push hx)

theorem all {r : Z → Env n → Z → Prop}
    (h : D (fun (M : Z) (e : Env (n+1)) => r M (Fin.tail e) (e 0))) :
    D (fun M e => ∀ x ∈ M, r M e x) :=
  (ex (r := fun M e x => ¬r M e x) h.neg).neg.congr (by simp)

theorem exb (i : Fin n) {r : Z → Env n → Z → Prop}
    (h : D (fun (M : Z) (e : Env (n+1)) => r M (Fin.tail e) (e 0))) :
    D (fun M e => ∃ x ∈ e i, r M e x) := by
  refine (ex (r := fun M e x => x ∈ e i ∧ r M e x) ((mem 0 i.succ).conj h)).congr ?_
  intro M B e he
  exact ⟨fun ⟨x,_,hx,k⟩ => ⟨x,hx,k⟩,fun ⟨x,hx,k⟩ => ⟨x,B.trans.mem_trans hx (he i),hx,k⟩⟩

theorem allb (i : Fin n) {r : Z → Env n → Z → Prop}
    (h : D (fun (M : Z) (e : Env (n+1)) => r M (Fin.tail e) (e 0))) :
    D (fun M e => ∀ x ∈ e i, r M e x) :=
  (exb i (r := fun M e x => ¬r M e x) h.neg).neg.congr (by simp)


theorem unordered (i j k : Fin n) :
    D (fun _ e => e i = ({e j,e k} : Z)) := by
  have h : D (fun _ e => e j ∈ e i ∧ e k ∈ e i ∧ ∀ z ∈ e i, z = e j ∨ z = e k) :=
    (mem j i).conj ((mem k i).conj (allb i (r := fun _ e z => z = e j ∨ z = e k)
      ((eq 0 j.succ).disj (eq 0 k.succ))))
  refine h.congr ?_
  intro _ _ e _
  constructor
  · rintro ⟨hj,hk,h⟩
    exact ZFSet.ext fun z => Iff.trans
      (show z ∈ e i ↔ z = e j ∨ z = e k from ⟨h z,by rintro (rfl|rfl) <;> assumption⟩) mem_pair.symm
  · intro he
    rw [he]
    simp

theorem pairEq (i j k : Fin n) : D (fun _ e => e i = pair (e j) (e k)) := by
  have h : D (fun M e => ∃ u ∈ M, ∃ v ∈ M, u = ({e j,e j} : Z) ∧
      v = ({e j,e k} : Z) ∧ e i = ({u,v} : Z)) := by
    apply ex
    apply ex
    exact (unordered 1 j.succ.succ j.succ.succ).conj
      ((unordered 0 j.succ.succ k.succ.succ).conj (unordered i.succ.succ 1 0))
  refine h.congr ?_
  intro M B e he
  constructor
  · rintro ⟨_,_,_,_,rfl,rfl,h⟩
    simpa [ZFSet.pair] using h
  · intro h
    have g := B.model.checkFragment B.P
    exact ⟨_,g.upair (he j) (he j),_,g.upair (he j) (he k),rfl,rfl,
      by simpa [ZFSet.pair] using h⟩

theorem pairMem (i j k : Fin n) : D (fun _ e => pair (e i) (e j) ∈ e k) := by
  have h : D (fun _ e => ∃ u ∈ e k, u = pair (e i) (e j)) := by
    apply exb
    exact pairEq 0 i.succ j.succ
  exact h.congr (by simp)

theorem triple (i j k l : Fin n) :
    D (fun _ e => pair (e i) (pair (e j) (e k)) ∈ e l) := by
  have h : D (fun M e => ∃ u ∈ M, u = pair (e j) (e k) ∧ pair (e i) u ∈ e l) := by
    apply ex
    exact (pairEq 0 j.succ k.succ).conj (pairMem i.succ 0 l.succ)
  refine h.congr ?_
  intro M B e he
  exact ⟨fun ⟨_,_,rfl,k⟩ => k, fun k' => ⟨_,(B.model.checkFragment B.P).pair
    (he j) (he k),rfl,k'⟩⟩

set_option maxHeartbeats 1500000
theorem side (C O R p a b : Fin n) :
    D (fun M e => EqFormula.Side M (e C) (e O) (e R) (e p) (e a) (e b)) := by
  unfold EqFormula.Side
  apply all
  apply allb
  apply imp
  · apply pairMem
  apply allb
  apply imp
  · apply pairMem
  apply imp
  · apply pairMem
  apply allb
  apply imp
  · apply pairMem
  apply exb
  apply ex
  apply exb
  apply conj
  · apply pairMem
  apply conj
  · apply pairMem
  apply conj
  · apply pairMem
  · apply triple

theorem post (C O R : Fin n) : D (fun M e => EqFormula.Post M (e C) (e O) (e R)) := by
  unfold EqFormula.Post
  apply allb
  apply all
  apply all
  apply imp
  · apply triple
  apply conj <;> apply side

theorem forced (C O p a b : Fin n) :
    D (fun M e => EqFormula.Forced M (e C) (e O) (e p) (e a) (e b)) := by
  unfold EqFormula.Forced
  apply ex
  apply conj
  · apply post
  · apply triple

theorem member (C O p a b : Fin n) :
    D (fun M e => DecisionFormula.Member M (e C) (e O) (e p) (e a) (e b)) := by
  unfold DecisionFormula.Member DecisionFormula.Witness
  apply allb
  apply imp
  · apply pairMem
  apply exb
  apply conj
  · apply pairMem
  apply ex
  apply exb
  apply conj
  · apply pairMem
  apply conj
  · apply pairMem
  · apply forced

end D
end FO
end IU1083
