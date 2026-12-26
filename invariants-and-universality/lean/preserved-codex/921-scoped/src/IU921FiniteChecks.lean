import IU921Recursive

namespace InvariantsUniversality.TypicalConstantSelection
open Primrec

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem cp_comp {p : β → Prop} (hp : ComputablePred p)
    {f : α → β} (hf : Primrec f) : ComputablePred fun x => p (f x) := by
  obtain ⟨_,h⟩ := hp
  exact ⟨_,h.comp hf.to_comp⟩

theorem cp_and {p q : α → Prop} (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun x => p x ∧ q x := by
  classical
  apply Computable.computablePred
  exact (Primrec.and.to_comp.comp hp.decide hq.decide).of_eq fun _ => by simp

theorem cp_imp {p q : α → Prop} (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun x => p x → q x :=
  (cp_and hp hq.not).not.of_eq fun _ => by tauto

theorem cp_ball {n : α → ℕ} (hn : Primrec n) {p : α → ℕ → Prop}
    (hp : ComputablePred fun a : α × ℕ => p a.1 a.2) :
    ComputablePred fun a => ∀ j < n a, p a j := by
  classical
  let f (a : α) (i : ℕ) := decide (p a i)
  have hf : Computable₂ f := hp.decide
  let check (a : α) := Nat.rec (motive := fun _ => Bool) true
    (fun i b => b && f a i)
  have hc : Computable (fun a => check a (n a)) := by
    apply Computable.nat_rec (h := fun a b => b.2 && f a b.1) hn.to_comp (Computable.const true)
    exact (Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  apply Computable.computablePred
  apply hc.of_eq
  intro a
  suffices ∀ k, check a k = decide (∀ j < k, p a j) from this _
  intro k
  induction k with
  | zero => simp [check]
  | succ k ih =>
    change (check a k && f a k) = _
    rw [ih]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, f, Nat.forall_lt_succ_right]

theorem cp_mem {L : α → List β} (hl : Primrec L) {p : α → β → Prop}
    (hp : ComputablePred fun a : α × β => p a.1 a.2) [Inhabited β] :
    ComputablePred fun a => ∀ b ∈ L a, p a b := by
  have h := cp_ball (list_length.comp hl) (p := fun a i => p a ((L a).getD i default))
    (cp_comp hp (fst.pair ((list_getD default).comp (hl.comp fst) snd)))
  refine h.of_eq fun a => ⟨?_,?_⟩
  · intro hh b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hb
    simpa only [List.getD_eq_getElem _ _ hi] using hh i hi
  · intro hh i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact hh _ (List.getElem_mem _)

def decodeD [Inhabited α] (i : ℕ) : α := (Encodable.decode i).getD default

theorem pr_decodeD [Inhabited α] : Primrec (decodeD (α := α)) :=
  option_getD_default.comp Primrec.decode

@[simp] theorem decodeD_encode [Inhabited α] (a : α) :
    decodeD (Encodable.encode a) = a := by simp [decodeD]

theorem cp_nodup {l : α → List β} (hl : Primrec l) [Inhabited β] :
    ComputablePred fun a => (l a).Nodup := by
  let p (a : α) (i j : ℕ) := (l a).getD i default = (l a).getD j default → i = j
  have h : ComputablePred fun a => ∀ i < (l a).length, ∀ j < (l a).length, p a i j := by
    apply cp_ball (list_length.comp hl)
    apply cp_ball (list_length.comp (hl.comp fst))
    have hf : Primrec fun a : (α × ℕ) × ℕ => l a.1.1 := hl.comp (fst.comp fst)
    exact cp_imp (Primrec.eq.comp ((list_getD default).comp hf (snd.comp fst))
      ((list_getD default).comp hf snd)).computablePred
      (Primrec.eq.comp (snd.comp fst) snd).computablePred
  refine h.of_eq fun a => ?_
  rw [List.nodup_iff_injective_get]
  unfold p
  constructor
  · intro h i j e
    apply Fin.ext
    exact h i i.isLt j j.isLt (by rw [List.getD_eq_getElem _ _ i.isLt,
      List.getD_eq_getElem _ _ j.isLt]; exact e)
  · intro h i hi j hj e
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at e
    exact congrArg Fin.val (h (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) e)

def dataAt [Inhabited α] (s : Word) (i : ℕ) : α := decodeD (s.getD i 0)

theorem pr_dataAt [Inhabited α] : Primrec₂ (dataAt (α := α)) :=
  pr_decodeD.comp₂ (list_getD 0)

theorem dataAt_pref [Inhabited α] (w : Baire) {n i : ℕ} (hi : i < n) :
    dataAt (α := α) (pref w n) i = decodeD (w i) := by
  simp only [dataAt, pget, List.getD_eq_getElem _ _ (show i < (pref w n).length by simpa)]

theorem fill_pref {δ : Type} [Inhabited δ] (s : List δ) :
    pref (fun i => s.getD i default) s.length = s := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp only [pget, List.getD_eq_getElem _ _ hi]

theorem pref_getD {δ : Type} (x : ℕ → δ) (a : δ) {n i : ℕ} (hi : i < n) :
    (pref x n).getD i a = x i := by
  rw [List.getD_eq_getElem _ _ (show i < (pref x n).length by simpa)]
  simp

end InvariantsUniversality.TypicalConstantSelection
