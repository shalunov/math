import Parameterized922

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

def wrap (x : X) (a : α) := zip x (probe (encode a))

theorem A.wrap_proj [Inhabited α] (h : A p) :
    IU923.proj id (fun w => p (left ∘ w) (decodeD (right (w 0)))) := by
  obtain ⟨P,g,e⟩ := h
  have d : Ar (fun r (_ : ℕ) => data (slice r 0) = left ∘ data r) := by
    simp only [funext_iff,Function.comp_apply]
    exact Ar.all (((dataFn 0).eq ((tape_fn 0).map pl.to_comp)).sub snd)
  have f : Fn (fun r (_ : ℕ) => decodeD (right (data r 0)) : RealVar → ℕ → α) :=
    (((tape_fn 0).sub (const 0)).map pr.to_comp).map pr_decodeD.to_comp
  refine (IU923.proj_of_ar (p := fun r => data (slice r 0) = left ∘ data r ∧ P (slice r 0) (decodeD (right (data r 0)))) (d.conj (((Fn.lift (const 0)).pair f).subst (ar_slice g)))
    (tape_fn 0)).congr fun x => ?_
  constructor
  · rintro ⟨r,⟨b,c⟩,rfl⟩
    exact (e _ _).mpr ⟨_,b,c⟩
  intro k
  obtain ⟨v,dv,gv⟩ := (e _ _).mp k
  obtain ⟨r,hr,hs⟩ := supplyAll x (fun _ => v)
  exact ⟨r,⟨by rw [hs,hr]; exact dv,by rw [hs,hr]; exact gv⟩,hr⟩

theorem A.code [Inhabited α] (h : A p) :
    ∃ t : IU923.PR, ∀ x a, p x a ↔ ∃ z : X, ∀ n,
      IU923.run t (pair (IU923.pre (wrap x a) n) (IU923.pre z n)) = 0 := by
  obtain ⟨t,e⟩ := h.wrap_proj
  exact ⟨t,fun x a => by
    apply Iff.trans _ (e (wrap x a))
    simp [wrap,zip,probe,left,right,Function.comp_def,decodeD_encode]⟩

theorem pre_wrap {j : β → α} {k : β → ℕ} (hj : Computable j) (hk : Computable k) :
    Fn (fun r a => IU923.pre (wrap (data r) (j a)) (k a)) := by
  have d : Fn (fun r (z : β × ℕ) => wrap (data r) (j z.1) z.2) := by
    unfold wrap zip probe
    exact pair_fn ((tape_fn 0).sub snd) (.lift (Computable.encode.comp (hj.comp fst)))
  have g := Numerical.fn_word (f := fun r a => wrap (data r) (j a)) d hk
  simp only [pref_word] at g
  exact g.map Computable.encode

theorem A.tree [Inhabited α] (h : A p) :
    ∃ T : X → α × S → Prop, Ar (fun r => T (data r)) ∧
      ∀ x a, p x a ↔ ∃ z, ∀ n, T x (a,pref z n) := by
  obtain ⟨t,e⟩ := h.code
  refine ⟨fun x a => IU923.run t (pair (IU923.pre (wrap x a.1) a.2.length)
    (encode a.2)) = 0,?_,?_⟩
  · have d := pre_wrap (show Computable (fun a : α × S => a.1) from fst) (list_length.comp snd)
    exact ((pair_fn d (.lift (Computable.encode.comp snd))).map
      (Primrec.nat_iff.mpr t.run_nat_primrec).to_comp).eq (.lift (const 0))
  intro x a
  simp only [e,len]
  simp only [IU923.pre,pref_word]

def machine (e : ℕ) (x : X) (i : ℕ) :=
  ∃ z : X, ∀ n, ∃ t, run e (pair (IU923.pre (wrap x i) n) (IU923.pre z n)) t = some 0

theorem machine_A : A (fun x (a : ℕ × ℕ) => machine a.1 x a.2) := by
  have f : Ar (fun r (a : ℕ × ℕ) => ∀ n, ∃ t, run a.1
      (pair (IU923.pre (wrap (data r) a.2) n) (IU923.pre (IU923.tape 1 r) n)) t = some 0) := by
    apply Ar.all
    apply Ar.ex
    have g := pre_wrap (show Computable (fun a : ((ℕ × ℕ) × ℕ) × ℕ => a.1.1.2)
      from snd.comp (fst.comp fst)) (snd.comp fst)
    have d := (pref_fn 1).sub (show Computable (fun a : ((ℕ × ℕ) × ℕ) × ℕ => a.1.2)
      from snd.comp fst)
    simp only [pref_word] at d
    have m := pair_fn g (d.map Computable.encode)
    exact (((Fn.lift (fst.comp (fst.comp fst))).pair (m.pair (.lift snd))).map
      run_pr.to_comp).eq (.lift (const (some 0)))
  refine ⟨_,f,fun x a => ?_⟩
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨r,hr⟩ := tape_surj (fun j => if j = 0 then x else z)
    exact ⟨r,hr 0,by rw [show data r = x from hr 0,hr 1]; exact hz⟩
  rintro ⟨r,rfl,d⟩
  exact ⟨_,d⟩

theorem machine_complete {P : X → ℕ → Prop} (h : A P) :
    ∃ e, ∀ x i, machine e x i ↔ P x i := by
  obtain ⟨t,f⟩ := h.code
  obtain ⟨e,he⟩ := (label_indices _).mpr (Primrec.nat_iff.mpr t.run_nat_primrec).to_comp
  refine ⟨e,fun x i => ?_⟩
  rw [f,machine]
  refine exists_congr fun z => forall_congr' fun n => ?_
  generalize pair _ _ = j
  constructor
  · intro u
    exact Part.mem_unique ((labels_eval _ _).mp he j)
      (Nat.Partrec.Code.evaln_complete.mpr u)
  intro u
  rw [← u]
  exact he j

end
end RealTests
end IU922
