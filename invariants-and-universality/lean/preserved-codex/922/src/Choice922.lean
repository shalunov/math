import Fixed922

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

open Numerical
open TypicalConstantSelection (Cert)

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem A.cert {p : X → α → Prop} (h : Cert p) : A p := by
  obtain ⟨t,ht,e⟩ := h
  refine ⟨_,Ar.all (s := fun r (i : α) n => t (i,pref (data r) n,pref (IU923.tape 1 r) n))
    (((Fn.lift fst).pair (((pref_fn 0).sub snd).pair ((pref_fn 1).sub snd))).subst
      (Ar.atom ht)),fun x a => (e x a).trans ?_⟩
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨r,hr⟩ := tape_surj (fun j => if j = 0 then x else z)
    exact ⟨r,hr 0,fun n => by rw [data,hr 0,hr 1]; exact hz n⟩
  rintro ⟨r,rfl,d⟩
  exact ⟨_,d⟩

theorem A.witness {p : X → X → α → Prop}
    (h : A (fun x => p (left ∘ x) (right ∘ x))) : A (fun x i => ∃ y, p x y i) := by
  obtain ⟨P,hp,e⟩ := h
  have f : Ar (fun r (_ : α) => left ∘ data (slice r 0) = data r) := by
    simp only [funext_iff,Function.comp_apply]
    exact Ar.all ((((dataFn 0).map pl.to_comp).eq (tape_fn 0)).sub snd)
  refine ⟨_,f.conj ((ar_slice hp).sub ((const 0).pair Computable.id)),fun x i => ?_⟩
  constructor
  · rintro ⟨y,b⟩
    have j : p (left ∘ zip x y) (right ∘ zip x y) i := by
      simpa only [Function.comp_def,zip,left,right,unpair_pair] using b
    obtain ⟨v,d,w⟩ := (e _ _).mp j
    obtain ⟨r,hr,hs⟩ := supplyAll x (fun _ => v)
    exact ⟨r,hr,by rw [hs,hr,d]; simp only [Function.comp_def,zip,left,unpair_pair]
                   exact ⟨trivial,w⟩⟩
  rintro ⟨r,rfl,k,t⟩
  rw [← k]
  exact ⟨_,(e _ _).mpr ⟨slice r 0,rfl,t⟩⟩

theorem earliest {R : Node → Node → Prop} (h : ∃ i, Acc R (start i)) :
    ∃! i, (∀ j, cmp R (start i) (start j)) ∧ ∀ j, j < i → shorter R (start i) (start j) := by
  classical
  obtain ⟨k,hk⟩ := h
  have d : ∃ i, ∀ j, cmp R (start i) (start j) := by
    suffices ∀ b, Acc R b → ∀ l, cmp R (start l) b → ∃ i, ∀ j, cmp R (start i) (start j)
      from this _ hk k (cmp.refl _ _)
    intro b hb
    induction hb with
    | intro b a ih =>
      intro l hl
      by_cases g : ∀ j, cmp R (start l) (start j)
      · exact ⟨_,g⟩
      obtain ⟨j,v⟩ := not_forall.mp g
      have u := hl.acc (Acc.intro _ a)
      have r : shorter R (start j) (start l) := by
        by_cases t : Acc R (start j)
        · exact alternative t v
        exact (v (alternative u (fun e => t (e.acc u))).le).elim
      obtain ⟨p,hp,y⟩ := r.weak hl
      exact ih p hp _ y
  let i := Nat.find d
  have l : ∀ j, cmp R (start i) (start j) := Nat.find_spec d
  have m := (l k).acc hk
  have s (j) (hj : j < i) : shorter R (start i) (start j) :=
    alternative m fun t => Nat.find_min d hj (fun a => t.trans (l a))
  refine ⟨i,⟨l,s⟩,fun j u => ?_⟩
  exact le_antisymm (le_of_not_gt (fun t => irref m ((l j).short (u.2 i t))))
    (le_of_not_gt (fun t => irref m ((s j t).weak (u.1 i))))

theorem choose_index {p : X → ℕ → Prop} (h : A (fun x i => ¬p x i))
    (u : ∀ x, ∃ i, p x i) :
    ∃ f : X → ℕ, A (fun x i => f x = i) ∧ ∀ x, p x (f x) := by
  obtain ⟨R,e,hc,hs⟩ := trees h
  have ex (x) : ∃ i, Acc (R x) (start i) := by simpa only [e,not_not] using u x
  let r := fun x i => (∀ j, cmp (R x) (start i) (start j)) ∧
    ∀ j, j < i → shorter (R x) (start i) (start j)
  have g : A r := by
    apply A.and
    · exact A.all hc
    apply A.all
    exact ((hs.or (A.ar (p := fun _ z => z.1 ≤ z.2) (.le fst snd))).iff fun _ _ => by
      simp only [imp_iff_not_or,not_lt,or_comm])
  choose f hf using fun x => (earliest (ex x)).exists
  refine ⟨f,g.iff (fun x i => ⟨fun b => (earliest (ex x)).unique (hf x) b,
    fun b => b ▸ hf x⟩),fun x => ?_⟩
  obtain ⟨i,hi⟩ := ex x
  exact not_not.mp ((e _ _).mp (((hf x).1 i).acc hi))

end
end RealTests
end IU922
