import Simultaneous922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922


namespace RealTests
open JPCube.Effective (Ar Fn RealVar)
open Computable
open IU923 (tape_fn tape_surj)
open Encodable (encode)
open TypicalConstantSelection (decodeD decodeD_encode pr_decodeD)

noncomputable section

abbrev data := IU923.tape 0

variable {α β : Type} [Primcodable α] [Primcodable β]

def A (p : X → α → Prop) : Prop :=
  ∃ P : RealVar → α → Prop, Ar P ∧ ∀ x a, p x a ↔ ∃ r, data r = x ∧ P r a

def Dual (p : X → α → Prop) := A p ∧ A (fun x i => ¬p x i)

theorem supplyAll (x : X) (v : ℕ → RealVar) : ∃ r, data r = x ∧ ∀ i, slice r i = v i := by
  obtain ⟨u,hu⟩ := tape_surj (fun _ => x)
  let r : RealVar := fun j => Nat.casesOn j.unpair.1 (fun i => u (pair 0 i)) v j.unpair.2
  refine ⟨r,Eq.trans ?_ (hu 0),fun i => ?_⟩
  · funext i
    simp [data,IU923.tape,r,Encodable.encode_prod_val]
  funext j
  simp [slice,r]

theorem dataFn (k : ℕ) : Fn (fun r => data (slice r k)) :=
  (ar_slice (tape_fn 0).graph).sub ((const k).pair Computable.id)

variable {p q : X → α → Prop}

theorem A.iff (h : A p) (e : ∀ x a, p x a ↔ q x a) : A q := by
  obtain ⟨P,h,f⟩ := h
  exact ⟨P,h,fun x a => (e x a).symm.trans (f x a)⟩

theorem A.ar (h : Ar (fun r => p (data r))) : A p := by
  refine ⟨_,h,fun x a => ⟨fun g => ?_,by rintro ⟨_,rfl,e⟩; exact e⟩⟩
  obtain ⟨r,e⟩ := tape_surj (fun _ => x)
  exact ⟨r,e 0,by rw [show data r = x from e 0]; exact g⟩

theorem A.sub (h : A p) {f : β → α} (hf : Computable f) :
    A (fun x i => p x (f i)) := by
  obtain ⟨_,g,e⟩ := h
  exact ⟨_,g.sub hf,fun _ _ => e _ _⟩

theorem A.pull (h : A p) {f : X → β → X} {i : X → β → α}
    (hf : Fn (fun r (z : β × ℕ) => f (data r) z.1 z.2))
    (hi : Fn (fun r => i (data r))) : A (fun x j => p (f x j) (i x j)) := by
  obtain ⟨P,g,e⟩ := h
  have u : Ar (fun r j => data (slice r 0) = f (data r) j) := by
    simp only [funext_iff]
    exact Ar.all (((dataFn 0).sub snd).eq hf)
  refine ⟨_,u.conj (((Fn.lift (const 0)).pair hi).subst (ar_slice g)),fun x j => ?_⟩
  simp only [e]
  constructor
  · rintro ⟨v,d,w⟩
    obtain ⟨r,hr,hs⟩ := supplyAll x (fun _ => v)
    exact ⟨r,hr,by rw [hs,hr]; exact ⟨d,w⟩⟩
  rintro ⟨r,rfl,d,w⟩
  exact ⟨_,d,w⟩

theorem A.and (h : A p) (k : A q) : A (fun x i => p x i ∧ q x i) := by
  obtain ⟨P,g,e⟩ := h
  obtain ⟨Q,b,c⟩ := k
  have eq (j : ℕ) : Ar (fun r (_ : α) => data (slice r j) = data r) := by
    simp only [funext_iff]
    exact Ar.all ((((dataFn j).eq (tape_fn 0))).sub snd)
  refine ⟨_,((eq 0).conj ((ar_slice g).sub ((const 0).pair Computable.id))).conj
    ((eq 1).conj ((ar_slice b).sub ((const 1).pair Computable.id))),fun x i => ?_⟩
  simp only [e,c]
  constructor
  · rintro ⟨⟨u,a,d⟩,⟨v,l,m⟩⟩
    obtain ⟨r,hr,hs⟩ := supplyAll x (fun j => if j = 0 then u else v)
    exact ⟨r,hr,by simp only [hs,hr,↓reduceIte,one_ne_zero]; exact ⟨⟨a,d⟩,l,m⟩⟩
  rintro ⟨r,rfl,⟨a,d⟩,l,m⟩
  exact ⟨⟨_,a,d⟩,_,l,m⟩

theorem A.or (h : A p) (k : A q) : A (fun x i => p x i ∨ q x i) := by
  obtain ⟨P,g,e⟩ := h
  obtain ⟨Q,b,c⟩ := k
  exact ⟨_,g.disj b,fun x i => by simp only [e,c,and_or_left,exists_or]⟩

theorem A.ex {s : X → α → β → Prop} (h : A (fun x (z : α × β) => s x z.1 z.2)) :
    A (fun x i => ∃ b, s x i b) := by
  obtain ⟨P,g,e⟩ := h
  refine ⟨_,Ar.ex (p := fun r i b => P r (i,b)) g,fun x i => ?_⟩
  exact (exists_congr fun b => e x (i,b)).trans (by simp only [← exists_and_left]; rw [exists_comm])

theorem A.all {s : X → α → β → Prop} (h : A (fun x (z : α × β) => s x z.1 z.2)) :
    A (fun x i => ∀ b, s x i b) := by
  obtain ⟨P,g,e⟩ := h
  have d : Ar (fun r (z : α × β) => data (slice r (encode z.2)) = data r) := by
    simp only [funext_iff]
    apply Ar.all
    have f : Fn (fun r (z : (α × β) × ℕ) => data (slice r (encode z.1.2)) z.2) :=
      (ar_slice (tape_fn 0).graph).sub
        ((Computable.encode.comp (snd.comp (fst.comp fst))).pair ((snd.comp fst).pair snd))
    exact f.eq ((tape_fn 0).sub snd)
  refine ⟨_,Ar.all (s := fun r i b => data (slice r (encode b)) = data r ∧
    P (slice r (encode b)) (i,b)) (d.conj ((ar_slice g).sub
      ((Computable.encode.comp snd).pair Computable.id))),fun x i => ?_⟩
  constructor
  · intro u
    choose v hv using fun b => (e x (i,b)).mp (u b)
    obtain ⟨r,hr,hs⟩ := supplyAll x (Function.extend encode v (fun _ _ => False))
    refine ⟨r,hr,fun b => ?_⟩
    rw [hs,Encodable.encode_injective.extend_apply,hr]
    exact hv b
  rintro ⟨r,rfl,v⟩ b
  exact (e _ (i,b)).mpr ⟨_,v b⟩

end
end RealTests
end IU922
