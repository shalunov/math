import Choice922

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

variable {α β : Type} [Primcodable α] [Primcodable β] {p q : X → α → Prop}

theorem A.iso {p : X → X → Prop} (h : Simple (fun x => p (left ∘ x) (right ∘ x))) :
    an p := by
  obtain ⟨t,c,e⟩ := simple_an h
  have d : Primrec (fun a : T => (merge a).map left) :=
    Primrec.list_map merge_pr (Primrec₂.mk (pl.comp Primrec.snd))
  refine ⟨_,pre c (d.pair (d.pair (Primrec.snd.comp Primrec.snd))),fun x y => ?_⟩
  have g (z n) : (merge (triple x y z n)).map left = pref (zip x y) n := by
    simp only [merge,triple,len,List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply,get _ (List.mem_range.mp hi),left,zip,unpair_pair]
  have m : p x y ↔ ∃ z, ∀ n, t (pref (zip x y) n,pref (zip x y) n,pref z n) := by
    simpa only [Function.comp_def,zip,left,right,unpair_pair] using e (zip x y) (zip x y)
  exact m.trans (exists_congr fun z => forall_congr' fun n => by
    simp only [triple] at g
    rw [g])

theorem graph_delta {s : X → X} (h : A (fun x (p : ℕ × ℕ) => s x p.1 = p.2)) :
    delta (fun x y => s x = y) := by
  have pos : A (fun x n => s (left ∘ x) n = right (x n)) :=
    h.pull (f := fun x _ => left ∘ x) (i := fun x n => (n,right (x n)))
      (((tape_fn 0).map pl.to_comp).sub snd)
      ((Fn.lift Computable.id).pair ((tape_fn 0).map pr.to_comp))
  have neg : A (fun x n => ¬s (left ∘ x) n = right (x n)) := by
    have g : A (fun x (p : ℕ × ℕ) => s (left ∘ x) p.1 = p.2 ∧ ¬ p.2 = right (x p.1)) :=
      (h.pull (f := fun x _ => left ∘ x) (i := fun _ p => p)
        (((tape_fn 0).map pl.to_comp).sub snd) (.lift Computable.id)).and
      (A.ar (((Fn.lift snd).eq (((tape_fn 0).map pr.to_comp).sub fst)).neg))
    exact (A.ex (s := fun x n m => s (left ∘ x) n = m ∧ ¬m = right (x n)) g).iff
      fun _ _ => by simp
  constructor
  · exact A.iso ((A.all (s := fun x (_ : ℕ) n => s (left ∘ x) n = right (x n))
      (pos.sub snd)).iff fun _ _ => funext_iff.symm)
  exact A.iso ((A.ex (s := fun x (_ : ℕ) n => ¬s (left ∘ x) n = right (x n))
    (neg.sub snd)).iff fun _ _ => not_forall.symm.trans (not_congr funext_iff.symm))

theorem A.tape {f : X → X → α → Prop}
    (h : Ar (fun r => f (data r) (IU923.tape 1 r))) :
    A (fun x i => ∃ y, f x y i) := by
  refine ⟨_,h,fun x i => ?_⟩
  constructor
  · rintro ⟨y,k⟩
    obtain ⟨r,hr⟩ := tape_surj (fun j => if j = 0 then x else y)
    exact ⟨r,hr 0,by rw [data,hr 0,hr 1]; exact k⟩
  rintro ⟨r,rfl,k⟩
  exact ⟨_,k⟩

theorem A.eval {f : X → β} (h : A (fun x b => f x = b))
    {s : X → α → β → Prop} (g : A (fun x (i : α × β) => s x i.1 i.2)) :
    A (fun x i => s x i (f x)) := by
  exact (A.ex (s := fun x i b => f x = b ∧ s x i b)
    ((h.sub snd).and g)).iff fun _ _ => by simp

end
end RealTests
end IU922
