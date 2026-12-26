import IU923Unary
import IU923Arith
import IU923Word
import IU923Trees
import IU923Graph

/-! Effective transport by unary coding. The image of a lightface set
uses the graph in both directions and an explicit test for being outside
the range. The inverse on singletons only needs the positive graph. -/

open Set InvariantsUniversality.RowPermutation
open InvariantsUniversality.JPCube.Effective

namespace IU923
namespace Unary

def digits (x : C) : B := fun n => (x n).toNat

theorem digits_injective : Function.Injective digits := by
  intro x y h
  funext n
  have he : (x n).toNat = (y n).toNat := congrFun h n
  cases h₁ : x n <;> cases h₂ : y n <;> simp_all only [Bool.toNat_true, Bool.toNat_false,
    Nat.zero_ne_one, Nat.one_ne_zero]

open Primrec in
theorem unaryWord_primrec : Primrec unaryWord := by
  have hr : Primrec (fun n : ℕ => List.replicate n false) := by
    refine (nat_rec₁ (f := fun _ v => false :: v) []
      (list_cons.comp (const false) snd).to₂).of_eq ?_
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.rec_add_one, List.replicate_succ, ih]
  have hb := list_concat.comp hr (const true)
  exact list_flatMap Primrec.id (hb.comp snd).to₂

theorem digits_encodeB_fn {f : RealVar → B} (hf : Fn f) :
    Fn (fun r => digits (encodeB (f r))) := by
  have hw := ((word_fn hf).sub Computable.succ).map unaryWord_primrec.to_comp
  have hd := hw.map₂ (Fn.lift Computable.id) Primrec.list_getElem?.to_comp
  have ht := (hd.map₂ (Fn.lift (Computable.const false)) Primrec.option_getD.to_comp).map
    (Primrec.dom_bool Bool.toNat).to_comp
  have he (y : B) (n : ℕ) :
      ((unaryWord (List.ofFn fun j : Fin n.succ => y j))[n]?.getD false).toNat =
        digits (encodeB y) n := by
    change ((prefixBits y (n+1))[n]?.getD false).toNat = _
    rw [List.getElem?_eq_getElem (start_ge y (n+1))]
    rfl
  simpa only [id_eq, he] using ht

private theorem project_tape {P : B → Prop} (h : Ar (fun r (_ : ℕ) => P (tape 0 r))) :
    proj id P := by
  refine (proj_of_ar h (tape_fn 0)).congr (fun y => ?_)
  constructor
  · rintro ⟨r, hP, rfl⟩
    exact hP
  · intro hy
    obtain ⟨r, hr⟩ := tape_surj (fun _ => y)
    exact ⟨r, (hr 0).symm ▸ hy, hr 0⟩

private theorem light_tape {P : B → Prop} (h : Ar (fun r (_ : ℕ) => P (tape 0 r))) :
    light id P :=
  ⟨project_tape h, project_tape (P := fun w => ¬P w) h.neg⟩

/-- The first component of a pair of Baire reals is the unary code
of the second component, with each output bit represented by 0 or 1. -/
theorem light_graph :
    light (fun p : B × B => pairB p.1 p.2)
      (fun p => p.1 = digits (encodeB p.2)) := by
  have h : light id (fun w => run .fst ∘ w = digits (encodeB (run .snd ∘ w))) := by
    apply light_tape
    have h₁ := (tape_fn 0).map (Primrec.nat_iff.mpr PR.fst.run_nat_primrec).to_comp
    have h₂ := (tape_fn 0).map (Primrec.nat_iff.mpr PR.snd.run_nat_primrec).to_comp
    simp_rw [funext_iff]
    apply Ar.all
    exact (h₁.eq (digits_encodeB_fn h₂)).sub Computable.snd
  refine (h.comp_recode (d := fun p : B × B => pairB p.1 p.2)
    (fun p => pairB p.1 p.2) .ident (by intros; simp)).congr ?_
  intro p
  rw [fst_pairB, snd_pairB]

theorem light_graph_cantor :
    light (fun p : B × C => pairB p.1 (digits p.2)) (fun p => encodeB p.1 = p.2) := by
  refine (light_graph.comp_recode (d := fun p : B × C => pairB p.1 (digits p.2))
    (fun p => (digits p.2, p.1)) (.pair .snd .fst) (by intros; simp [pairB])).congr ?_
  intro p
  exact digits_injective.eq_iff.trans eq_comm

/-- Infinitely many delimiters. The negative side tests that some tail
contains no delimiter. -/
theorem light_range : light digits (fun x => x ∈ range encodeB) := by
  have h : light id (fun w : B => ∀ m : ℕ, ∃ i : ℕ, w (m+i) = 1) := by
    apply light_tape
    apply Ar.all
    apply Ar.ex
    exact ((tape_fn 0).sub (Primrec.nat_add.to_comp.comp
      (Computable.snd.comp Computable.fst) Computable.snd)).eq (.lift (Computable.const 1))
  refine (h.comp_recode (d := digits) digits .ident (by intros; simp)).congr ?_
  intro x
  simp only [digits, Bool.toNat_eq_one, mem_range_encodeB_iff]

theorem projected_image {A : Set B} (h : proj id (fun y => y ∈ A)) :
    proj digits (fun x => x ∈ encodeB '' A) := by
  have h₁ : proj (fun p : B × C => pairB p.1 (digits p.2)) (fun p => p.1 ∈ A) :=
    (h.comp Prod.fst).recode .fst (by intros; simp [pairB])
  exact (h₁.and light_graph_cantor.1).exists_real (c := digits)

end Unary

open Unary

theorem light_encodeB {A : Set B} (h : light id (fun y => y ∈ A)) :
    light (fun x : ℕ → Bool => fun n => (x n).toNat) (fun x => x ∈ encodeB '' A) := by
  refine ⟨projected_image h.1, ?_⟩
  have hn := projected_image (A := Aᶜ) h.2
  refine (light_range.2.or hn).congr fun x => ?_
  rw [image_compl_eq_range_sdiff_image isEmbedding_encodeB.injective]
  have hs : x ∈ encodeB '' A → x ∈ range encodeB := fun hx => image_subset_range _ _ hx
  simp only [mem_sdiff]
  tauto

theorem hyp_of_encodeB {y : B} (h : hyp (fun n => (encodeB y n).toNat)) : hyp y := by
  have hy : proj (fun p : B × B => pairB p.1 p.2) (fun p => p.1 = digits (encodeB y)) :=
    (h.1.comp Prod.fst).recode .fst (by intros; simp [pairB])
  apply hyp_of_proj_eq
  refine ((hy.and light_graph.1).exists_real (c := id)).congr fun z => ?_
  simp only [exists_eq_left, digits_injective.eq_iff, isEmbedding_encodeB.injective.eq_iff]
  exact eq_comm

end IU923
