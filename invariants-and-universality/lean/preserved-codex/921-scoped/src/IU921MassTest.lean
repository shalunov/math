import IU921WitnessBounds

open Set Filter MeasureTheory
open scoped ENNReal
open InvariantsUniversality.RowPermutation (Ω μ)

namespace InvariantsUniversality.TypicalConstantSelection

abbrev Table := List (Bits × Word)

def Checked (T : Test) (y b : Word) (n : ℕ) (u : Bits × Word) : Prop :=
  u.1.length = n ∧ u.2.length = n ∧
  (∀ i < n, u.2.getD i 0 ≤ b.getD i 0) ∧
  ∀ i < n+1, T ((u.1.take i, y.take i), u.2.take i)

def Mass (T : Test) (y b : Word) (n : ℕ) (L : Table) : Prop :=
  (L.map Prod.fst).Nodup ∧ 2^n ≤ L.length * 2 ∧ ∀ u ∈ L, Checked T y b n u

theorem half_mass (S : List Bits) (n : ℕ) (len : ∀ s ∈ S, s.length = n) (nd : S.Nodup) :
    1 / 2 ≤ μ (cells S) ↔ 2^n ≤ S.length * 2 := by
  rw [ENNReal.div_le_iff (by norm_num) (by finiteness),
    ← ENNReal.mul_le_mul_iff_left (c := 2^n) (by positivity) (by finiteness),
    one_mul, mul_right_comm, cells_mass S n len nd]
  norm_cast

theorem mass_sound {T : Test} {y b : Baire} {n : ℕ} {L : Table}
    (h : Mass T (pref y n) (pref b n) n L) :
    1 / 2 ≤ μ (feasible T y b n) := by
  obtain ⟨nd,hc,hv⟩ := h
  have len : ∀ s ∈ L.map Prod.fst, s.length = n := by
    intro s hs
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
    exact (hv u hu).1
  refine ((half_mass _ n len nd).mpr (by simpa using hc)).trans (measure_mono ?_)
  intro x hx
  obtain ⟨s,hS,hs⟩ := mem_iUnion₂.mp hx
  obtain ⟨⟨a,v⟩,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
  obtain ⟨ha,hv,hb,hp⟩ := hv _ hu
  let w (i : ℕ) := v.getD i default
  have ew : pref w n = v := by rw [← show v.length = n from hv]; exact fill_pref v
  have ex : pref (flat x) n = a := by rw [← show a.length = n from ha]; exact hs
  refine ⟨w,fun i hi => ?_,fun i hi => ?_⟩
  · have q := hb i hi
    change v.getD i 0 ≤ (pref b n).getD i 0 at q
    rw [pref_getD b 0 hi] at q
    exact q
  · have q := hp i (Nat.lt_succ_of_le hi)
    change T ((a.take i, (pref y n).take i), v.take i) at q
    rw [← ex,← ew,ptake _ hi,ptake _ hi,ptake _ hi] at q
    exact q

theorem mass_complete {T : Test} {y b : Baire} {n : ℕ}
    (h : 1 / 2 ≤ μ (feasible T y b n)) :
    ∃ L, Mass T (pref y n) (pref b n) n L := by
  let A := (fun x : Ω => pref (flat x) n) '' feasible T y b n
  have fin : A.Finite := by
    apply (finite_range (fun f : Fin n → Bool => List.ofFn f)).subset
    rintro _ ⟨x,_,rfl⟩
    refine ⟨fun i => flat x i, List.ext_getElem (by simp) ?_⟩
    intro i _ _
    simp
  let S := fin.toFinset.toList
  have mem (s : Bits) : s ∈ S ↔ s ∈ A := by simp [S]
  have len : ∀ s ∈ S, s.length = n := by
    intro s hs
    obtain ⟨x,_,rfl⟩ := (mem s).mp hs
    exact plen _ _
  have nd : S.Nodup := Finset.nodup_toList _
  have sub : feasible T y b n ⊆ cells S := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨_,List.mem_toFinset.mpr ((mem _).mpr ⟨x,hx,rfl⟩),cell_pref x n⟩
  have count := (half_mass S n len nd).mp (h.trans (measure_mono sub))
  have ext (s : Bits) (hs : s ∈ S) :
      ∃ v, Checked T (pref y n) (pref b n) n (s,v) := by
    obtain ⟨x,⟨w,hb,hp⟩,rfl⟩ := (mem _).mp hs
    refine ⟨pref w n, plen _ _, plen _ _, fun i hi => ?_, fun i hi => ?_⟩
    · exact (pref_getD w 0 hi).le.trans ((hb i hi).trans (pref_getD b 0 hi).ge)
    · have le := Nat.le_of_lt_succ hi
      simpa only [Pass, ptake _ le] using (show Pass T x y w i from hp i le)
  choose! f hf using ext
  refine ⟨S.map fun s => (s, f s),?_, by simpa using count,?_⟩
  · simpa [List.map_map,Function.comp_def] using nd
  · intro u hu
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
    exact hf s hs

end InvariantsUniversality.TypicalConstantSelection
