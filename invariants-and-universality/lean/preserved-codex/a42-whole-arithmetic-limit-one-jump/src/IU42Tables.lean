/-
Coding fixed tables into one degree. The input reals can vary over a cone.
There is no effectiveness requirement on a strategy or on its threshold
table before that cone is chosen.
-/
import IU42Cost

open Set MeasureTheory Encodable
set_option autoImplicit false
noncomputable section
namespace IUA42

def join (a r : Tape) : Tape := fun i => bif i.unpair.1 == 0 then a i.unpair.2 else r i.unpair.2
@[simp] theorem join_left (a r : Tape) (k : ℕ) : join a r (Nat.pair 0 k) = a k := by simp [join]
@[simp] theorem join_right (a r : Tape) (k : ℕ) : join a r (Nat.pair 1 k) = r k := by simp [join]

theorem left_red (a r : Tape) : Red a (join a r) :=
  redBit (((readBit (red_refl (join a r))).comp
    (Primrec₂.natPair.comp (.const 0) .id).computableIn).of_eq (join_left a r))

theorem right_red (a r : Tape) : Red r (join a r) :=
  redBit (((readBit (red_refl (join a r))).comp
    (Primrec₂.natPair.comp (.const 1) .id).computableIn).of_eq (join_right a r))

theorem join_red {a r y : Tape} (ha : Red a y) (hr : Red r y) : Red (join a r) y :=
  redBit ((Primrec.beq.comp (Primrec.fst.comp .unpair) (.const 0)).computableIn.cond
    ((readBit ha).comp (Primrec.snd.comp .unpair).computableIn)
    ((readBit hr).comp (Primrec.snd.comp .unpair).computableIn))

theorem measurable_join {α : Type} [MeasurableSpace α] {a r : α → Tape}
    (ha : Measurable a) (hr : Measurable r) : Measurable fun x => join (a x) (r x) := by
  refine Measurable.of_eval fun i => ?_
  unfold join
  cases i.unpair.1 == 0 with
  | true => exact (measurable_pi_apply _).comp ha
  | false => exact (measurable_pi_apply _).comp hr

theorem sequence_code (b : SeqNat) : ∃ d, ComputableIn (bits d) b := by
  let d : Tape := fun i => decide (b i.unpair.1 = i.unpair.2)
  have hc := (readBit (red_refl d)).comp (Primrec₂.natPair.comp .fst .snd).computableIn
  have he (n : ℕ) : ∃ k, d (Nat.pair n k) = true := ⟨b n,by simp [d]⟩
  refine ⟨d,(ComputableIn.least (p := fun n k => d (Nat.pair n k)) hc.to₂ he).of_eq ?_⟩
  intro n
  have := Nat.find_spec (he n)
  simpa [d,eq_comm] using this

def Initial (n : ℕ) (x u : Tape) : Prop := ∀ i < n, x i = u i

theorem Initial.mono {n m : ℕ} {x u : Tape} (h : Initial n x u) (hm : m ≤ n) : Initial m x u :=
  fun i hi => h i (lt_of_lt_of_le hi hm)

theorem initial_of_pref {n : ℕ} {x u : Tape} (h : pref x n = pref u n) : Initial n x u := by
  intro i hi
  have he := congrArg (fun L => L[i]?) h
  simp only [pref_get x hi,pref_get u hi,Option.some.injEq] at he
  cases a : x i <;> cases b : u i <;> simp [a,b] at he ⊢

/-- Finite input use, without any implied computability of the use. -/
def FinUse {α : Type} (f : Tape → α) : Prop :=
  ∃ n, ∀ x u, Initial n x u → f x = f u

namespace FinUse
variable {α β ι : Type} {f : Tape → α} {g : Tape → β}

theorem const (a : α) : FinUse fun _ => a := ⟨0,fun _ _ _ => rfl⟩
theorem bit (i : ℕ) : FinUse fun x => x i := ⟨i+1,fun _ _ h => h i (by omega)⟩
theorem post (h : FinUse f) (u : α → β) : FinUse fun x => u (f x) :=
  let ⟨k,hk⟩ := h
  ⟨k,fun x y h' => congrArg u (hk x y h')⟩
theorem prod (h : FinUse f) (h' : FinUse g) : FinUse fun x => (f x,g x) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  exact ⟨max k l,fun x u he => Prod.ext
    (hk x u (he.mono (le_max_left ..))) (hl x u (he.mono (le_max_right ..)))⟩

theorem family [Fintype ι] {f : Tape → ι → α} (h : ∀ i, FinUse fun x => f x i) : FinUse f := by
  unfold FinUse at h
  choose d hd using h
  exact ⟨Finset.univ.sup d,fun x u he => funext fun i =>
    hd i x u (he.mono (Finset.le_sup (Finset.mem_univ i)))⟩

theorem factor (h : FinUse f) : ∃ n, ∃ p : (Fin n → Bool) → α,
    ∀ x, f x = p (fun i => x i.val) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,fun t => f fun i => if hi : i < n then t ⟨i,hi⟩ else false,?_⟩
  intro x
  apply hn
  intro i hi
  simp [hi]

theorem measurable [MeasurableSpace α] (h : FinUse f) : Measurable f := by
  obtain ⟨n,p,hp⟩ := h.factor
  rw [funext hp]
  exact (measurable_of_countable p).comp
    (Measurable.of_eval (fun i : Fin n => measurable_pi_apply i.val))

theorem bdd {f : Tape → ℕ} (h : FinUse f) : ∃ M, ∀ x, f x ≤ M := by
  obtain ⟨n,p,hp⟩ := h.factor
  obtain ⟨M,hM⟩ := (Set.finite_range p).bddAbove
  exact ⟨M,fun x => hM (show f x ∈ Set.range p from ⟨_,(hp x).symm⟩)⟩

end FinUse

def FinMap (f : Tape → Tape) : Prop := ∀ i, FinUse fun x => f x i

theorem FinMap.measurable {f : Tape → Tape} (hf : FinMap f) : Measurable f :=
  Measurable.of_eval fun i => (hf i).measurable

theorem FinMap.table {f : Tape → Tape} (hf : FinMap f) :
    ∃ d, ∀ y, Red d y → ∀ x, Red x y → Red (f x) y := by
  classical
  unfold FinMap FinUse at hf
  choose m hm using hf
  obtain ⟨c,hc⟩ := sequence_code m
  let s : Tape := fun k => decide (∃ i x, k = encode (i,pref x (m i)) ∧ f x i = true)
  have hs (i : ℕ) (x : Tape) : s (encode (i,pref x (m i))) = f x i := by
    rw [Bool.eq_iff_iff]
    simp only [s,decide_eq_true_eq]
    constructor
    · rintro ⟨j,u,he,hu⟩
      have h := Encodable.encode_injective he
      obtain ⟨rfl,hp⟩ := Prod.mk.inj h
      exact (hm i x u (initial_of_pref hp)).trans hu
    · exact fun h => ⟨i,x,rfl,h⟩
  refine ⟨join c s,fun y hy x hx => ?_⟩
  have hmy := lower (red_trans (left_red c s) hy) hc
  have hl := (lower hx (pref_rec x)).comp hmy
  have ht := Primrec.encode.computableIn.comp (Primrec.id.computableIn.pair hl)
  exact redBit (((readBit (red_trans (right_red c s) hy)).comp ht).of_eq (fun i => hs i x))

theorem perm_base (e : Equiv.Perm ℕ) :
    ∃ d, ∀ a, Red d a → ∀ r, Same (join a (r ∘ e)) (join a r) := by
  have he : FinMap fun r => r ∘ e := fun i => FinUse.bit (e i)
  have hi : FinMap fun r => r ∘ e.symm := fun i => FinUse.bit (e.symm i)
  obtain ⟨u,hu⟩ := he.table
  obtain ⟨v,hv⟩ := hi.table
  refine ⟨join u v,fun a ha r => ⟨?_,?_⟩⟩
  · exact join_red (left_red a r) (hu _ (red_trans (red_trans (left_red u v) ha)
      (left_red a r)) r (right_red a r))
  · apply join_red (left_red a (r ∘ e))
    have h := hv _ (red_trans (red_trans (right_red u v) ha)
      (left_red a (r ∘ e))) (r ∘ e) (right_red a (r ∘ e))
    simpa [Function.comp_def] using h

end IUA42
