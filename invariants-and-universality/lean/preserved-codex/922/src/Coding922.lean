import Universal922
import IU921Quantifiers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

open TypicalConstantSelection (Cert Both Projection cert_ex both_ex both_cp cp_imp cp_ball)
open JPCube.Effective (RealVar Ar Sigma11 graphTest)

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem cert_pre {p : X → β → Prop} (h : Cert p) {f : α → β} (hf : Computable f) :
    Cert (fun x a => p x (f a)) := by
  obtain ⟨t,ht,et⟩ := h
  exact ⟨_,precomp ht ((hf.comp Computable.fst).pair Computable.snd),fun x a => et x (f a)⟩

theorem both_pre {p : X → β → Prop} (h : Both p) {f : α → β} (hf : Computable f) :
    Both (fun x a => p x (f a)) :=
  ⟨cert_pre h.1 hf,cert_pre h.2 hf⟩

def truth (x : X) : RealVar := fun i => x i = 0

theorem truth_both : Both truth := by
  have c {p : ℕ → Prop} (h : ComputablePred p) : Cert (fun x i => p (x i)) := by
    have e : ComputablePred (fun a : ℕ × S × S => a.1 < a.2.1.length → p (a.2.1.getD a.1 0)) :=
      cp_imp (Primrec.nat_lt.comp Primrec.fst
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))).computablePred
          (pre h ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.snd) Primrec.fst))
    refine ⟨_,e,fun x i => ⟨fun g => ⟨x,fun m l => ?_⟩,?_⟩⟩
    · change i < (pref x m).length at l
      rw [len] at l
      exact (get x l).symm ▸ g
    · rintro ⟨_,u⟩
      have h' : p ((pref x (i+1)).getD i 0) := u (i+1) (by simp)
      rwa [get x (Nat.lt_succ_self i)] at h'
  have h := (Primrec.eq.comp (Primrec.id (α := ℕ)) (Primrec.const 0)).computablePred
  exact ⟨c h,c h.not⟩

theorem ar_both {p : RealVar → α → Prop} (h : Ar p) :
    Both (fun x a => p (truth x) a) := by
  induction h with
  | atom h => exact both_cp h
  | read h => exact both_pre truth_both h
  | neg _ ih => exact ih.neg
  | conj _ _ i j => exact i.inter j
  | @ex a b _ _ q _ ih =>
    cases isEmpty_or_nonempty b with
    | inl h =>
      have c : ComputablePred (fun _ : a => False) :=
        (Primrec.eq.comp (Primrec.const (0 : ℕ)) (Primrec.const 1)).computablePred.of_eq
          (fun _ => by simp)
      exact (both_cp c).congr (fun _ _ => ⟨False.elim,fun ⟨z,_⟩ => h.false z⟩)
    | inr h =>
      let _ : Inhabited b := ⟨h.some⟩
      exact both_ex ih
  | sub _ h ih => exact both_pre ih h

theorem sigma_prefix {p : ℕ → Prop} (h : Sigma11 p) :
    Projection (fun n _ => n) {n | p n} := by
  classical
  obtain ⟨q,hq,eq⟩ := h
  have e : {n | p n} = {n | ∃ x : X, q (truth x) n} := by
    ext n
    rw [Set.mem_ofPred_eq,eq,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a,h⟩
      let x : X := fun i => if a i then 0 else 1
      have ex : truth x = a := by
        funext i
        by_cases g : a i <;> simp [truth,x,g]
      exact ⟨x,by rwa [ex]⟩
    exact fun ⟨x,h⟩ => ⟨truth x,h⟩
  rw [e]
  exact (ar_both hq).1.exists_real

theorem nat_analytic {p : ℕ → Prop} (h : Projection (fun n _ => n) {n | p n}) :
    an (fun x _ => p (x 0)) := by
  obtain ⟨t,ht,et⟩ := h
  have c : ComputablePred (fun a : T => ∀ i < a.1.length, t (a.1.getD 0 0,a.2.2.take i)) := by
    apply cp_ball (Primrec.list_length.comp Primrec.fst)
    exact pre ht (((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.const 0)).pair (Primrec.list_take.comp Primrec.snd
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  refine ⟨_,c,fun x _ => (et (x 0)).trans (exists_congr fun z => ?_)⟩
  simp only [len]
  constructor
  · intro g m i hi
    rw [get x ((Nat.zero_le i).trans_lt hi),take z hi.le]
    exact g i
  intro g m
  have a := g (m+1) m (Nat.lt_succ_self m)
  rwa [get x (Nat.succ_pos m),take z (Nat.le_succ m)] at a

theorem tag_encode (b : Option Bool) : Encodable.encode b = tag b := by
  rcases b with _ | (_ | _) <;> rfl

theorem mask_indices {q : Q} (h : JPCube.Hyperarithmetic (mask q)) :
    ∃ n, Decodes n q ∧ GraphCode (packIndex n) (tags q) := by
  have hp : delta (fun x _ => graphTest (mask q) (x 0)) :=
    ⟨nat_analytic (sigma_prefix h.1),nat_analytic (sigma_prefix h.2)⟩
  obtain ⟨n,hn,e⟩ := unary hp
  have d : Decodes n q := by
    refine ⟨hn,fun r k s => ?_⟩
    rw [e]
    simp [graphTest,mask,probe,query,cell,tag_encode,eq_comm]
  exact ⟨n,d,pack_decodes d⟩

theorem lower_index {L : ℕ → Q} (h : JPCube.Hyperarithmetic (bank L)) :
    ∃ n, GraphCode n (tags (lower L)) := by
  obtain ⟨_,_,g⟩ := mask_indices (lower_hyp h)
  exact ⟨_,g⟩

theorem fields_countable : Set.Countable {P : X → X → Prop | delta P} := by
  have h (P : X → X → Prop) (hp : P ∈ {P | delta P}) :
      ∃ n, P = (fun x y => Holds n (zip x y)) := by
    obtain ⟨n,_,e⟩ := field_index hp
    exact ⟨n,funext fun x => funext fun y => propext (e x y).symm⟩
  exact (Set.countable_range (fun n x y => Holds n (zip x y))).mono
    (fun P hp => (h P hp).imp fun _ e => e.symm)

end IU922
