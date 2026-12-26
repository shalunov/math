import IU1772Language
/-! A definable, monotone forcing relation. Existentials use actual ground certificates. Negations meet decision sets formed by first-order Separation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative
open IUActualGroundForcing ZFSet
variable {M : ZFSet.{u}} (P : InternalForcing M)


inductive Sentence : Type
  | eq (i j : Nat)
  | mem (i j : Nat)
  | conj (a b : Sentence)
  | neg (a : Sentence)
  | ex (a : Sentence)

def push {α : Type (u+1)} (x : α) (v : Nat → α) : Nat → α
  | 0 => x
  | i+1 => v i

def Holds (N : ZFSet.{u}) (v : Nat → ZFSet.{u}) : Sentence → Prop
  | .eq i j => v i = v j
  | .mem i j => v i ∈ v j
  | .conj a b => Holds N v a ∧ Holds N v b
  | .neg a => ¬ Holds N v a
  | .ex a => ∃ x ∈ N, Holds N (push x v) a

def Negative (M C O p : ZFSet.{u}) (f : ZFSet.{u} → Prop) :=
  ¬ ∃ q ∈ M, q ∈ C ∧ pair q p ∈ O ∧ f q

def Forces (M C O p : ZFSet.{u}) (v : Nat → ZFSet.{u}) : Sentence → Prop
  | .eq i j => EqFormula.Forced M C O p (v i) (v j)
  | .mem i j => DecisionFormula.Member M C O p (v i) (v j)
  | .conj a b => Forces M C O p v a ∧ Forces M C O p v b
  | .neg a => Negative M C O p (fun q => Forces M C O q v a)
  | .ex a => ∃ x ∈ M, Cert M C x ∧ Forces M C O p (push x v) a

abbrev Force (p : P.Conditions) (v : Nat → ZFSet.{u}) (a : Sentence) :=
  Forces M P.carrier P.orderCode p.val v a

variable {A : Type (u+1)} {V : (A → ZFSet.{u}) → Prop}
    {c o p : A → ZFSet.{u}} {v : A → Nat → ZFSet.{u}}

theorem def_force (a : Sentence) (hc : V c) (ho : V o) (hp : V p)
    (hv : ∀ i, V (fun w => v w i)) :
    Defin M V (fun w => Forces M (c w) (o w) (p w) (v w) a) := by
  induction a generalizing A with
  | eq i j => exact .fe hc ho hp (hv i) (hv j)
  | mem i j => exact .fm hc ho hp (hv i) (hv j)
  | conj a b ha hb => exact .conj (ha hc ho hp hv) (hb hc ho hp hv)
  | neg a ha =>
    exact .neg (.ex (.conj (.mem .new (.old hc))
      (.conj (.edge .new (.old hp) (.old ho))
        (ha (v := fun w => v w.2) (.old hc) (.old ho) .new (fun i => .old (hv i))))))
  | ex a ha =>
    exact .ex (.conj (.cert (.old hc) .new)
      (ha (v := fun w => push w.1 (v w.2)) (.old hc) (.old ho) (.old hp)
        (by rintro (_|i); exact .new; exact .old (hv i))))

def Names (v : Nat → ZFSet.{u}) := ∀ i, v i ∈ M ∧ HereditaryName P (v i)
variable {P} (B : GroundZF M) {w : Nat → ZFSet.{u}}

theorem Names.more (h : Names P w) {x} (hx : x ∈ M) (hn : HereditaryName P x) :
    Names P (push x w) := by
  rintro (_|i)
  · exact ⟨hx,hn⟩
  · exact h i

include B in
theorem force_mono (a : Sentence) (hw : Names P w) {s t : P.Conditions} (hst : P.le s t)
    (h : Force P t w a) : Force P s w a := by
  induction a generalizing w s t with
  | eq i j =>
    have e := fun p => internalEq_iff P (B.basic.eqFragment P) p (hw i).1 (hw j).1
    exact (e s).mpr (atomicForcesEq_mono hst ((e t).mp h))
  | mem i j =>
    have e := fun p => DecisionFormula.member_iff P (B.basic.eqFragment P) p (hw i).1 (hw j).1
    exact (e s).mpr (atomicForcesMem_mono hst ((e t).mp h))
  | conj a b ha hb => exact ⟨ha hw hst h.1,hb hw hst h.2⟩
  | neg a _ =>
    rintro ⟨r,hr,hrc,hrs,e⟩
    exact h ⟨r,hr,hrc,P.trans (p := ⟨r,hrc⟩) hrs hst,e⟩
  | ex a ha =>
    obtain ⟨x,hx,hc,e⟩ := h
    exact ⟨x,hx,hc,ha (hw.more hx ((certified P B hx).mp hc)) hst e⟩

variable {G : Set P.Conditions} (hG : Generic P G)
include B hG

theorem decide_at (a : Sentence) (hw : Names P w) :
    ∃ t ∈ G, Force P t w a ∨ Force P t w (.neg a) := by
  have df := fun b => def_force (M := M) (v := fun _ : ZFSet.{u} => w) b
    (Param.const P.carrier_mem) (.const P.order_mem) .arg (fun i => .const (hw i).1)
  obtain ⟨D,hD,hd⟩ := cut P B P.carrier_mem (.disj (df a) (df (.neg a)))
  have dense (s : P.Conditions) : ∃ t : P.Conditions, P.le t s ∧ t.val ∈ D := by
    by_cases h : Force P s w (.neg a)
    · exact ⟨s,P.refl _,(hd _).mpr ⟨s.property,.inr h⟩⟩
    unfold Force at h
    rw [Forces,Negative,not_not] at h
    obtain ⟨q,_,hq,le,e⟩ := h
    exact ⟨⟨q,hq⟩,le,(hd _).mpr ⟨hq,.inl e⟩⟩
  obtain ⟨t,ht,e⟩ := hG.meets hD (fun z hz => ((hd z).mp hz).1) dense
  exact ⟨t,ht,((hd _).mp e).2⟩

theorem forcing_truth (a : Sentence) (hw : Names P w) :
    Holds (extension P G) (fun i => val P G (w i)) a ↔ ∃ t ∈ G, Force P t w a := by
  induction a generalizing w with
  | eq i j =>
    rw [Holds,ground_atomic_eq P B.basic hG (hw i).1 (hw j).1]
    exact exists_congr fun p => and_congr_right fun _ =>
      (internalEq_iff P (B.basic.eqFragment P) p (hw i).1 (hw j).1).symm
  | mem i j =>
    rw [Holds,ground_atomic_mem P B.basic hG (hw i).1 (hw j).1]
    exact exists_congr fun p => and_congr_right fun _ =>
      (DecisionFormula.member_iff P (B.basic.eqFragment P) p (hw i).1 (hw j).1).symm
  | conj a b ha hb =>
    rw [Holds,ha hw,hb hw]
    constructor
    · rintro ⟨⟨p,hp,e⟩,q,hq,f⟩
      obtain ⟨r,hr,rp,rq⟩ := hG.directed hp hq
      exact ⟨r,hr,force_mono B a hw rp e,force_mono B b hw rq f⟩
    · rintro ⟨p,hp,e,f⟩
      exact ⟨⟨p,hp,e⟩,p,hp,f⟩
  | neg a ha =>
    rw [Holds,ha hw]
    constructor
    · intro h
      obtain ⟨p,hp,e|e⟩ := decide_at B hG a hw
      · exact (h ⟨p,hp,e⟩).elim
      · exact ⟨p,hp,e⟩
    · rintro ⟨p,hp,n⟩ ⟨q,hq,e⟩
      obtain ⟨r,_,rp,rq⟩ := hG.directed hp hq
      exact n ⟨r.val,P.down P.carrier_mem r.property,r.property,rp,force_mono B a hw rq e⟩
  | ex a ha =>
    rw [Holds]
    have aux (x : ZFSet.{u}) (hx : x ∈ M) (hn : HereditaryName P x) :
        Holds (extension P G) (push (val P G x) (fun i => val P G (w i))) a ↔
        ∃ p ∈ G, Force P p (push x w) a := by
      rw [← ha (hw.more hx hn)]
      have e : push (val P G x) (fun i => val P G (w i)) =
          (fun i => val P G (push x w i)) := by funext i; cases i <;> rfl
      rw [e]
    constructor
    · rintro ⟨y,hy,e⟩
      obtain ⟨x,hx,hn,rfl⟩ := (mem_extension P G y).mp hy
      obtain ⟨p,hp,f⟩ := (aux x hx hn).mp e
      exact ⟨p,hp,x,hx,(certified P B hx).mpr hn,f⟩
    · rintro ⟨p,hp,x,hx,hc,e⟩
      have hn := (certified P B hx).mp hc
      exact ⟨_,(mem_extension P G _).mpr ⟨x,hx,hn,rfl⟩,(aux x hx hn).mpr ⟨p,hp,e⟩⟩

end MixedBV.Ground.Relative
end
