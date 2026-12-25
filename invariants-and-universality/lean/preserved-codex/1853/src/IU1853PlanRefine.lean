import IU1853Plan
import IU1853ConeMono

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

variable {ι : Type} {a b : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}

variable {κ : Type} {s : ℕ → ℕ} {T : ι → κ → BinNode}
    {G : (ι → κ) → (ι → BinNode) → Prop}

/-- One finite fusion requirement in the normalization on p. 55.
Each cell of the live front has its own cone. On the designated
tuple the same color works at arbitrarily high synchronized levels,
preserving all earlier requirements. -/
theorem Rich.refine_one [Finite ι] [Nonempty ι] (h : Rich s T G)
    (ih : OneHD ι) (hs : StrictMono s) {q : ℕ}
    (ht : ∀ i u, (T i u).length = s q)
    (x : ι → κ) (c : (ι → BinNode) → Bool) :
    ∃ d ≥ q, ∃ T' : ι → κ → BinNode,
      (∀ i u, (T' i u).length = s d ∧ T i u <+: T' i u) ∧
      ∃ b : Bool, Rich s T' (fun w z => G w z ∧ (w = x → c z = b)) := by
  classical
  choose m hm M hM hCov hG using h
  let r (i : ι) := T i (x i)
  let A (j : ℕ) (i : ι) :=
    M j i (x i) ∪ {z : BinNode | z.length = s j ∧ ¬ r i <+: z}
  have hA (j : ℕ) : Covers s j (A j) := by
    intro i u hu
    by_cases he : r i <+: u
    · obtain ⟨z,hz,huz⟩ := hCov j i (x i) u hu he
      exact ⟨z,Or.inl hz,huz⟩
    · exact ⟨u,Or.inr ⟨hu,he⟩,List.prefix_rfl⟩
  obtain ⟨f,hf⟩ := sampled_compactness hs A hA (fun _ => c)
  have hr : r ∈ vectorLevel s q := fun i => ht i (x i)
  obtain ⟨d,hd,t,htd,hrt,b,hb⟩ := cone_mono ih hs hr f
  let T' (i : ι) (u : κ) := if u = x i then t i else padLevel (s d) (T i u)
  have hT' (i : ι) (u : κ) : (T' i u).length = s d ∧ T i u <+: T' i u := by
    unfold T'
    split
    · subst u
      exact ⟨htd i,hrt i⟩
    · exact ⟨padLevel_length ((ht i u).trans_le (hs.monotone hd)),padLevel_prefix _ _⟩
  refine ⟨d,hd,T',hT',b,?_⟩
  intro n
  let k := max d n
  obtain ⟨j,hj,N,hN,hcover,hcol⟩ := hf t k b (hb k (le_max_left _ _))
  have hkj : k ≤ j := (le_max_left _ _).trans hj
  have hnj : n ≤ j := (le_max_right _ _).trans hkj
  let B (i : ι) (u : κ) := {z ∈ M j i u | T' i u <+: z ∧ (u = x i → z ∈ N i)}
  refine ⟨m j,hnj.trans (hm j),B,fun i u z hz => ⟨(hM j i u z hz.1).1,hz.2.1⟩,?_,?_⟩
  · intro i u v hv he
    by_cases hu : u = x i
    · subst u
      have he' : t i <+: v := by simpa only [T',ite_true] using he
      obtain ⟨z,hz,hvz⟩ := (hcover.mono hs (le_max_right d n)) i v hv he'
      have hz' : z ∈ M j i (x i) :=
        (hN i hz).resolve_right (fun h' => h'.2 ((hrt i).trans (he'.trans hvz)))
      exact ⟨z,⟨hz',he.trans hvz,fun _ => hz⟩,hvz⟩
    · have hle := hv.trans_le (hs.monotone hnj)
      obtain ⟨z,hz,hvz⟩ := hCov j i u _ (padLevel_length hle)
        (((hT' i u).2.trans he).trans (padLevel_prefix _ _))
      have hp := (padLevel_prefix _ _).trans hvz
      exact ⟨z,⟨hz,he.trans hp,fun h' => (hu h').elim⟩,hp⟩
  · intro w z hz
    refine ⟨hG j w z (fun i => (hz i).1),?_⟩
    rintro rfl
    exact hcol z (fun i => (hz i).2.2 rfl)

#print axioms Rich.refine_one

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
