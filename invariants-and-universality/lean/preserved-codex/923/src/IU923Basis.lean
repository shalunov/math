import IU921Basis
import IU923Arith
import IU923Trees
import IU923Word

/-!
Transport between the prefix tests of §9.2.3 and the public effective
basis lemma on Baire space.
-/

namespace IU923

open InvariantsUniversality.JPCube.Effective

namespace Basis

open Computable in
/-- The tape index and prefix length may both vary in the matrix. -/
theorem witness_word_fn :
    Fn (fun r (p : ℕ × ℕ) => List.ofFn fun i : Fin p.2 => tape (p.1+1) r i) := by
  have read : Fn (fun r (p : ℕ × ℕ) => tape (p.1+1) r p.2) := by
    apply Fn.least (p := fun r (p : ℕ × ℕ) m => r (Encodable.encode (p.1+1, p.2, m)))
    exact Ar.read (Computable.encode.comp ((succ.comp (fst.comp fst)).pair
      ((snd.comp fst).pair snd)))
  have h : Ar (fun r (z : (ℕ × ℕ) × List ℕ) =>
      z.2.length = z.1.2 ∧ ∀ i : ℕ, i < z.1.2 → tape (z.1.1+1) r i = fetch z.2 i) := by
    apply Ar.conj
    · exact Ar.eq (list_length.comp snd) (snd.comp fst)
    apply Ar.all
    exact (Ar.lt snd (snd.comp (fst.comp fst))).imp
      ((read.sub ((fst.comp (fst.comp fst)).pair snd)).eq
        (.lift (fetch_comp.comp (snd.comp fst) snd)))
  apply h.equiv
  rintro r ⟨⟨n, k⟩, u⟩
  change (u.length = k ∧ ∀ i : ℕ, i < k → tape (n+1) r i = fetch u i) ↔
    List.ofFn (fun i : Fin k => tape (n+1) r i) = u
  constructor
  · rintro ⟨rfl, hu⟩
    conv_rhs => rw [← List.ofFn_get u]
    refine congrArg List.ofFn (funext fun i => ?_)
    simpa [fetch, i.isLt] using hu i i.isLt
  · rintro rfl
    simp [fetch]
    intro i hi
    simp [hi]

open Computable in
private theorem all_digits_ar {T : (ℕ × ℕ) × List ℕ → Prop} (h : ComputablePred T) :
    Ar (fun r (_ : ℕ) => ∀ n k : ℕ, T ((n, tape 0 r n),
      List.ofFn fun i : Fin k => tape (n+1) r i)) := by
  apply Ar.all
  apply Ar.all
  have test : Fn (fun r (z : (ℕ × ℕ) × ℕ) =>
      ((z.1.2, tape 0 r z.1.2), List.ofFn fun i : Fin z.2 => tape (z.1.2+1) r i)) :=
    ((Fn.lift (snd.comp fst)).pair ((tape_fn 0).sub (snd.comp fst))).pair
      (witness_word_fn.sub ((snd.comp fst).pair snd))
  exact test.subst (.atom h)

open InvariantsUniversality.TypicalConstantSelection

private theorem pref_ofFn (x : B) (n : ℕ) : pref x n = List.ofFn fun i : Fin n => x i := by
  refine List.ext_getElem (by simp) ?_
  intro i hi hi'
  rw [pget x n i hi, List.getElem_ofFn]

open Primrec in
/-- The identical finite prefix represented as a word and as its natural code. -/
theorem to_projection {S : Set B} (h : proj id (fun y => y ∈ S)) : Projection pref S := by
  obtain ⟨t, ht⟩ := h
  have hr : Primrec (run t) := Primrec.nat_iff.mpr t.run_nat_primrec
  refine ⟨fun p => run t (Nat.pair (Encodable.encode p.1) (Encodable.encode p.2)) = 0,
    (Primrec.eq.comp (hr.comp (Primrec₂.natPair.comp
      (Primrec.encode.comp fst) (Primrec.encode.comp snd))) (const 0)).computablePred, ?_⟩
  intro x
  simp only [pref_ofFn]
  exact ht x

/-- Tape zero holds the candidate. Tape n+1 holds the entire graph
witness for the candidate's nth digit. -/
theorem of_digits {y : B} (h : Projection digitRead {p | y p.1 = p.2}) : hyp y := by
  obtain ⟨T, hT, e⟩ := h
  apply hyp_of_proj_eq
  refine (proj_of_ar (all_digits_ar hT) (tape_fn 0)).congr (fun x => ?_)
  constructor
  · rintro ⟨r, hr, rfl⟩
    funext n
    symm
    apply (e (n, tape 0 r n)).mpr
    refine ⟨tape (n+1) r, fun k => ?_⟩
    rw [pref_ofFn]
    exact hr n k
  · intro hxy
    subst x
    choose v hv using fun n => (e (n, y n)).mp rfl
    obtain ⟨r, hr⟩ := tape_surj (fun i => Nat.casesOn i y v)
    have hy : tape 0 r = y := hr 0
    have hw (n : ℕ) : tape (n+1) r = v n := hr (n+1)
    refine ⟨r, fun n k => ?_, hy⟩
    rw [hy, hw n, ← pref_ofFn]
    exact hv n k

end Basis

/-- A nonempty sigma-compact lightface set contains a hyperarithmetic real. -/
theorem sigma_basis {S : Set B} (he : light id (fun y => y ∈ S)) (hk : IsSigmaCompact S)
    (hne : S.Nonempty) : ∃ y ∈ S, hyp y := by
  obtain ⟨y, hy, hg⟩ := InvariantsUniversality.TypicalConstantSelection.effective_basis
    (S := S) ⟨Basis.to_projection he.1, Basis.to_projection (S := Sᶜ) he.2⟩ hk hne
  exact ⟨y, hy, Basis.of_digits hg.1⟩

end IU923
