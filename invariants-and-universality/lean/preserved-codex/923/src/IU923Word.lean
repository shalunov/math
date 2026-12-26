import IU923Graph

open InvariantsUniversality.JPCube.Effective
open Computable
namespace IU923

theorem word_fn {f : RealVar → B} (hf : Fn f) :
    Fn (fun r n => List.ofFn fun j : Fin n => f r j) := by
  have h : Ar (fun r (p : ℕ × List ℕ) =>
      p.2.length = p.1 ∧ ∀ i : ℕ, i < p.1 → f r i = fetch p.2 i) := by
    apply Ar.conj
    · exact Ar.eq (list_length.comp snd) fst
    apply Ar.all
    exact (Ar.lt snd (fst.comp fst)).imp
      ((hf.sub snd).eq (.lift (fetch_comp.comp (snd.comp fst) snd)))
  apply h.equiv
  rintro r ⟨n, v⟩
  change (v.length = n ∧ ∀ i : ℕ, i < n → f r i = fetch v i) ↔
    List.ofFn (fun j : Fin n => f r j) = v
  constructor
  · rintro ⟨rfl,hv⟩
    conv_rhs => rw [← List.ofFn_get v]
    refine congrArg List.ofFn (funext fun i => ?_)
    simpa [fetch, i.isLt] using hv i i.isLt
  · rintro rfl
    simp [fetch]
    intro i hi
    simp [hi]

end IU923
