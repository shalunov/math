import IU1853CarrierHDHL

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

/-- A representative at a sampled level is still on the original
carrier, even when its height varies through a factor. -/
theorem OnTree.unsample {ι : Type} {s g : ℕ → ℕ} {M : ι → Set BinNode}
    (h : OnTree (s ∘ g) M) : OnTree s M := by
  intro i z hz
  obtain ⟨j,hj⟩ := h i z hz
  exact ⟨g j,hj⟩

/-- Remark 3.8(2). Include the root and choose the next level
beyond the density witness for the preceding sampled level. -/
theorem hdhl_of_oneHD {ι : Type} [Nonempty ι] (h : OneHD ι) {s : ℕ → ℕ}
    (hs : StrictMono s) (h0 : s 0 = 0) : HDHL ι s := by
  intro Q hQ k _
  choose m hm using hQ
  let g : ℕ → ℕ := Nat.rec 0 (fun _ p => max k (max (m p) (p+1)))
  have hstep (j : ℕ) : g (j+1) = max k (max (m (g j)) (g j+1)) := rfl
  have hg : StrictMono g := by
    apply strictMono_nat_of_lt_succ
    intro j
    rw [hstep]
    exact (le_max_right (m (g j)) (g j + 1)).trans (le_max_right k _)
  have hk : k ≤ g 1 := le_max_left _ _
  have hnext (j : ℕ) : m (g j) ≤ g (j+1) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hno : ¬ SomewhereBox (s ∘ g) Qᶜ := by
    rintro ⟨d,r,hr,N,hN,hcov,hbox⟩
    cases d with
    | zero =>
      obtain ⟨i⟩ := ‹Nonempty ι›
      obtain ⟨j,hj,_⟩ := hr i
      exact Nat.not_lt_zero j hj
    | succ j =>
      have hroot (i : ι) : (r i).length ≤ s (g j) := by
        obtain ⟨p,hp,he⟩ := hr i
        exact he.trans_le ((hs.comp hg).monotone (Nat.le_of_lt_succ hp))
      let M (_ : ι) := {z : BinNode | InTree s z}
      have hM : Covers s (g (j+1)) M := fun _ u hu => ⟨u,⟨_,hu⟩,List.prefix_rfl⟩
      have hhit (B : ι → Set BinNode) (hb : ∀ i, B i ⊆ M i) (hc : Covers s (g (j+1)) B) :
          Hits s (fun z _ => z ∈ Q) (g j) [] B :=
        hm (g j) B (fun i _ hz => hb i hz) (hc.mono hs (hnext j))
      obtain ⟨z,hz,hzQ⟩ :=
        complete_to_level (a := s) (k := g j) (m := g (j+1)) (P := fun z _ => z ∈ Q)
          (y := []) (hs (hg (Nat.lt_succ_self j))).le hroot hM hhit N
          (fun i _ hz => hN.unsample i _ hz) hcov
      exact hbox z hz hzQ
  obtain ⟨N,hN,hcov,hbox⟩ := h (s ∘ g) (hs.comp hg) h0 Q hno
  have hc : Covers s (g 1) N := hcov
  exact ⟨N,hN.unsample,hc.mono hs hk,hbox⟩

/-- For the converse, a missing hit above a vector at level k
would give a complementary matrix covering level k+1 in that cone. -/
theorem oneHD_of_hdhl {ι : Type}
    (h : ∀ s : ℕ → ℕ, StrictMono s → s 0 = 0 → HDHL ι s) : OneHD ι := by
  intro s hs h0 Q hno
  apply h s hs h0 Q _ 1 (Nat.zero_lt_succ 0)
  intro k
  refine ⟨k+1,?_⟩
  intro M hM hc r hr
  by_contra hmiss
  apply hno
  let N (i : ι) := {z ∈ M i | r i <+: z}
  refine ⟨k+1,r,fun i => ⟨k,Nat.lt_succ_self k,hr i⟩,N,?_,?_,?_⟩
  · exact hM.sub (fun _ _ hz => hz.1)
  · intro i u hu hru
    obtain ⟨z,hz,huz⟩ := hc i u hu
    exact ⟨z,⟨hz,hru.trans huz⟩,huz⟩
  · exact fun z hz hq => hmiss ⟨z,fun i => (hz i).1,fun i => (hz i).2,hq⟩

#print axioms OnTree.unsample
#print axioms hdhl_of_oneHD
#print axioms oneHD_of_hdhl

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
