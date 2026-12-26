import IU491EffectiveSeparation
import JPCube
import Mathlib.Computability.RE

/-! Arithmetic matrices for the lightface tests used in the column lemma.
All first-order variables range over types with primitive recursive codings.
There is just one free set variable, later bound by an existential quantifier. -/

namespace InvariantsUniversality.JPCube

open JP491EffectiveSeparation

def LightfaceDelta11 (A : Set Cantor) : Prop :=
  ∃ P N : Test, Computable P ∧ Computable N ∧ TreeOK P ∧ TreeOK N ∧
    projSet P = A ∧ projSet N = Aᶜ

def RecursiveColumns {J : Type*} (col : ℕ → J) : Prop :=
  ComputablePred (fun p : ℕ × ℕ => col p.1 = col p.2)

namespace Effective

abbrev RealVar := ℕ → Prop

inductive Ar : {α : Type} → [Primcodable α] → (RealVar → α → Prop) → Prop
  | atom {α : Type} [Primcodable α] {p : α → Prop} (h : ComputablePred p) :
      Ar (fun _ => p)
  | read {α : Type} [Primcodable α] {f : α → ℕ} (h : Computable f) :
      Ar (fun r x => r (f x))
  | neg {α : Type} [Primcodable α] {p : RealVar → α → Prop} (h : Ar p) :
      Ar (fun r x => ¬p r x)
  | conj {α : Type} [Primcodable α] {p q : RealVar → α → Prop} (hp : Ar p) (hq : Ar q) :
      Ar (fun r x => p r x ∧ q r x)
  | ex {α β : Type} [Primcodable α] [Primcodable β] {p : RealVar → α → β → Prop}
      (h : Ar (fun r (z : α × β) => p r z.1 z.2)) : Ar (fun r x => ∃ y, p r x y)
  | sub {α β : Type} [Primcodable α] [Primcodable β] {p : RealVar → β → Prop}
      {f : α → β} (hp : Ar p) (hf : Computable f) : Ar (fun r x => p r (f x))

/-- Effective analytic subsets of the naturals, in existential set normal form. -/
def Sigma11 (P : ℕ → Prop) : Prop :=
  ∃ M : RealVar → ℕ → Prop, Ar M ∧ ∀ n, P n ↔ ∃ r, M r n

def graphTest (f : ℕ → Option Bool) (n : ℕ) : Prop :=
  Encodable.encode (f n.unpair.1) = n.unpair.2

end Effective

open Effective

def Hyperarithmetic (f : ℕ → Option Bool) : Prop :=
  Sigma11 (graphTest f) ∧ Sigma11 (fun n => ¬graphTest f n)

noncomputable def assignment (a : Cantor) (F : Set ℕ) (i : ℕ) : Option Bool := by
  classical
  exact if i ∈ F then none else some (a i)

namespace Effective
variable {α β γ δ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]

open Computable
namespace Ar
variable {p q : RealVar → α → Prop}

theorem equiv (hp : Ar p) (h : ∀ r x, p r x ↔ q r x) : Ar q :=
  (show p = q from funext fun r => funext fun x => propext (h r x)) ▸ hp

theorem disj (hp : Ar p) (hq : Ar q) : Ar (fun r x => p r x ∨ q r x) :=
  (hp.neg.conj hq.neg).neg.equiv fun _ _ => by tauto

theorem imp (hp : Ar p) (hq : Ar q) : Ar (fun r x => p r x → q r x) :=
  (hp.neg.disj hq).equiv fun _ _ => by tauto

theorem iff (hp : Ar p) (hq : Ar q) : Ar (fun r x => p r x ↔ q r x) :=
  ((hp.imp hq).conj (hq.imp hp)).equiv fun _ _ => iff_iff_implies_and_implies.symm

theorem all {s : RealVar → α → β → Prop} (hs : Ar (fun r (z : α × β) => s r z.1 z.2)) :
    Ar (fun r x => ∀ y, s r x y) :=
  (Ar.ex (p := fun r x y => ¬s r x y) hs.neg).neg.equiv fun _ _ => by simp

theorem rel {R : β → γ → Prop} (h : PrimrecRel R) {f : α → β} {g : α → γ}
    (hf : Computable f) (hg : Computable g) : Ar (fun _ x => R (f x) (g x)) :=
  .sub (.atom (PrimrecPred.computablePred h)) (hf.pair hg)

theorem eq {f g : α → β} (hf : Computable f) (hg : Computable g) :
    Ar (fun _ x => f x = g x) := rel Primrec.eq hf hg

theorem lt {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Ar (fun _ x => f x < g x) := rel Primrec.nat_lt hf hg

theorem le {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Ar (fun _ x => f x ≤ g x) := rel Primrec.nat_le hf hg

theorem mem {f : α → β} {g : α → List β} (hf : Computable f) (hg : Computable g) :
    Ar (fun _ x => f x ∈ g x) := by
  simp_rw [List.mem_iff_getElem?]
  apply Ar.ex
  exact Ar.eq (list_getElem?.comp (hg.comp fst) snd) (option_some.comp (hf.comp fst))

end Ar

def Fn (f : RealVar → α → β) : Prop := Ar (fun r (z : α × β) => f r z.1 = z.2)

namespace Fn
variable {f : RealVar → α → β} {g : RealVar → α → γ}

theorem graph (hf : Fn f) : Ar (fun r (z : α × β) => f r z.1 = z.2) := hf

theorem lift {k : α → β} (h : Computable k) : Fn (fun _ => k) :=
  Ar.eq (h.comp fst) snd

theorem sub {k : γ → α} (hf : Fn f) (h : Computable k) :
    Fn (fun r x => f r (k x)) :=
  hf.graph.sub ((h.comp fst).pair snd)

theorem pair (hf : Fn f) (hg : Fn g) : Fn (fun r x => (f r x, g r x)) := by
  exact ((hf.graph.sub (fst.pair (fst.comp snd))).conj
    (hg.graph.sub (fst.pair (snd.comp snd)))).equiv fun _ _ => by simp [Prod.ext_iff]

theorem subst {p : RealVar → β → Prop} (hf : Fn f) (h : Ar p) :
    Ar (fun r x => p r (f r x)) := by
  refine Ar.equiv (p := fun r x => ∃ b, f r x = b ∧ p r b) ?_ (by simp)
  apply Ar.ex
  exact hf.graph.conj (h.sub snd)

theorem comp {k : RealVar → β → γ} (hk : Fn k) (hf : Fn f) :
    Fn (fun r x => k r (f r x)) :=
  ((hf.sub fst).pair (.lift snd)).subst hk.graph

theorem map {k : β → γ} (hf : Fn f) (h : Computable k) :
    Fn (fun r x => k (f r x)) := (Fn.lift h).comp hf

theorem map₂ {k : β → γ → δ} (hf : Fn f) (hg : Fn g) (h : Computable₂ k) :
    Fn (fun r x => k (f r x) (g r x)) := (hf.pair hg).map h

theorem eq {k : RealVar → α → β} (hf : Fn f) (hk : Fn k) :
    Ar (fun r x => f r x = k r x) :=
  (hf.pair hk).subst (Ar.eq fst snd)

end Fn

open Classical in
noncomputable def least [Inhabited β] (p : β → Prop) : β :=
  if h : ∃ n, ∃ b, p b ∧ Encodable.encode b = n then
    (Nat.find_spec h).choose
  else default

theorem least_spec [Inhabited β] {p : β → Prop} (h : ∃ b, p b) : p (least p) := by
  classical
  obtain ⟨b, hb⟩ := h
  unfold least
  have H : ∃ n, ∃ z, p z ∧ Encodable.encode z = n := ⟨_, b, hb, rfl⟩
  rw [dite_eq_left H]
  exact (Nat.find_spec H).choose_spec.1

theorem least_iff [Inhabited β] (p : β → Prop) (b : β) :
    least p = b ↔ (p b ∧ ∀ y, p y → Encodable.encode b ≤ Encodable.encode y) ∨
      ((¬∃ y, p y) ∧ default = b) := by
  classical
  by_cases h : ∃ y, p y
  · have emin : ∀ y, p y → Encodable.encode (least p) ≤ Encodable.encode y := by
      intro y hy
      have H : ∃ n, ∃ z, p z ∧ Encodable.encode z = n := ⟨_, y, hy, rfl⟩
      unfold least
      rw [dite_eq_left H, (Nat.find_spec H).choose_spec.2]
      exact Nat.find_min' H ⟨y, hy, rfl⟩
    simp only [h, not_true, false_and, or_false]
    exact ⟨fun e => e ▸ And.intro (least_spec h) emin, fun hb =>
      Encodable.encode_injective (le_antisymm (emin b hb.1) (hb.2 _ (least_spec h)))⟩
  · have H : ¬∃ n, ∃ z, p z ∧ Encodable.encode z = n := fun ⟨_, y, hy, _⟩ => h ⟨y,hy⟩
    unfold least
    rw [dite_eq_right H]
    simp [h, show ¬p b from fun hb => h ⟨b,hb⟩]

theorem Fn.least [Inhabited β] {p : RealVar → α → β → Prop}
    (h : Ar (fun r (z : α × β) => p r z.1 z.2)) :
    Fn (fun r x => Effective.least (p r x)) := by
  unfold Fn
  simp_rw [least_iff]
  apply Ar.disj
  · refine h.conj ?_
    apply Ar.all
    exact (h.sub ((fst.comp fst).pair snd)).imp
      (Ar.le (Computable.encode.comp (snd.comp fst)) (Computable.encode.comp snd))
  · apply Ar.conj
    · apply Ar.neg
      apply Ar.ex
      exact h.sub ((fst.comp fst).pair snd)
    · exact Ar.eq (const _) snd

def fetch [Inhabited β] (l : List β) (i : ℕ) : β := (l[i]?).getD default

theorem fetch_comp [Inhabited β] : Computable₂ (fetch (β := β)) :=
  ((list_getElem?.comp fst snd).option_getD (const _)).to₂

omit [Primcodable β] in
theorem rec_iff [Inhabited β] (s : β) (step : ℕ → β → β) (n : ℕ) (b : β) :
    Nat.rec (motive := fun _ => β) s step n = b ↔
      ∃ l : List β, fetch l 0 = s ∧ fetch l n = b ∧
        ∀ i, i < n → step i (fetch l i) = fetch l (i+1) := by
  let t := Nat.rec (motive := fun _ => β) s step
  constructor
  · rintro rfl
    let l := (List.range (n+1)).map t
    have e (i : ℕ) (hi : i ≤ n) : fetch l i = t i := by
      simp [fetch, l, show i < n+1 by omega]
    exact ⟨l, e 0 (Nat.zero_le _), e n le_rfl, fun i hi => by
      rw [e i hi.le, e (i+1) hi]⟩
  · rintro ⟨l, h, e, hs⟩
    rw [← e]
    suffices ∀ i ≤ n, t i = fetch l i from this n le_rfl
    intro i hi
    induction i with
    | zero => exact h.symm
    | succ i ih =>
      rw [← hs i hi, ← ih (by omega)]

theorem Fn.iter [Inhabited β] {s : RealVar → β} {step : RealVar → ℕ → β → β}
    (hs : Fn (fun r (_ : Unit) => s r))
    (hf : Fn (fun r (z : ℕ × β) => step r z.1 z.2)) :
    Fn (fun r => Nat.rec (motive := fun _ => β) (s r) (step r)) := by
  unfold Fn
  simp_rw [rec_iff]
  apply Ar.ex
  apply Ar.conj
  · exact (Fn.lift (fetch_comp.comp snd (const 0))).eq (hs.sub (const ()))
  apply Ar.conj
  · exact Ar.eq (fetch_comp.comp snd (fst.comp fst)) (snd.comp fst)
  apply Ar.all
  refine (Ar.lt snd (fst.comp (fst.comp fst))).imp ?_
  exact (hf.sub (snd.pair (fetch_comp.comp (snd.comp fst) snd))).eq
    (.lift (fetch_comp.comp (snd.comp fst) (succ.comp snd)))

def pack (p : α → Prop) : RealVar := fun n => ∃ x, Encodable.encode x = n ∧ p x

theorem pack_apply (p : α → Prop) (x : α) : pack p (Encodable.encode x) ↔ p x := by
  simp [pack, Encodable.encode_injective.eq_iff]

theorem hyper_of_history (f : ℕ → Option Bool) (valid : RealVar → Prop)
    (hv : Ar (fun r (_ : Unit) => valid r)) (existsH : ∃ r, valid r)
    (out : RealVar → ℕ → Option Bool) (ho : Fn out)
    (unique : ∀ r, valid r → out r = f) : Hyperarithmetic f := by
  have h : Ar (fun r => graphTest (out r)) :=
    ((ho.sub (fst.comp unpair)).map Computable.encode).eq (.lift (snd.comp unpair))
  obtain ⟨r, hr⟩ := existsH
  have V := hv.sub (const (α := ℕ) ())
  constructor
  · exact ⟨_, V.conj h, fun n =>
      ⟨fun e => ⟨r, hr, (unique r hr).symm ▸ e⟩,
       fun ⟨s, hs, e⟩ => (unique s hs) ▸ e⟩⟩
  · exact ⟨_, V.conj h.neg, fun n =>
      ⟨fun e => ⟨r, hr, (unique r hr).symm ▸ e⟩,
       fun ⟨s, hs, e⟩ => (unique s hs) ▸ e⟩⟩

end Effective
end InvariantsUniversality.JPCube
