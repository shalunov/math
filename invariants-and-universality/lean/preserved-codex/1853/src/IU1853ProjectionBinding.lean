import IU1853CarrierHDHL

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

variable {ι : Type}

/-- A single matrix supplies the projection bound on each of the
three schedules. Every node on the earlier level has a unique lift. -/
theorem sampled_projection {a n : ℕ → ℕ} {l L : ℕ} (ha : StrictMono a) (hn : StrictMono n)
    (hl : 0 < l) (hL : l ≤ L) :
    ∃ M : ι → Set BinNode, ProjectionBound a (n l) (n L) M ∧
      ProjectionBound (sampled a n) (l+1) (L+1) M ∧
      ProjectionBound (splitSchedule a n) l L M ∧
      (∀ i, Set.BijOn (fun x : BinNode => x.take (a (n l))) (M i) {u | u.length = a (n l)}) := by
  obtain ⟨M,hlev,hcov,hinj,hslev,hscov⟩ := sampled_matrix (ι := ι) ha hn hL
  refine ⟨M,⟨hn.monotone hL,hlev,hcov,hinj⟩,⟨Nat.succ_le_succ hL,hslev,hscov,hinj⟩,?_,?_⟩
  · refine ⟨hL,?_,?_,?_⟩
    · unfold OnLevel
      rw [splitSchedule_level a n (hl.trans_le hL)]
      exact hlev
    · unfold Covers
      rw [splitSchedule_level a n hl]
      exact hcov
    · rw [splitSchedule_level a n hl]
      exact hinj
  · intro i
    refine Set.BijOn.mk ?_ (hinj i) ?_
    · intro x hx
      change (x.take (a (n l))).length = a (n l)
      rw [List.length_take,hlev i x hx,min_eq_left (ha.monotone (hn.monotone hL))]
    · intro u hu
      obtain ⟨x,hx,hux⟩ := hcov i u hu
      refine ⟨x,hx,?_⟩
      change x.take (a (n l)) = u
      rw [← (show u.length = a (n l) from hu)]
      exact (List.prefix_iff_eq_take.1 hux).symm

def projectTo (s : ℕ → ℕ) (l : ℕ) (N : ι → Set BinNode) : ι → Set BinNode :=
  fun i => (fun x : BinNode => x.take (s l)) '' N i

/-- Project any submatrix. The projection retains exactly the cones
met in each factor at every earlier level, including the root. -/
theorem ProjectionBound.submatrix {s : ℕ → ℕ} {l L : ℕ} {M N : ι → Set BinNode}
    (h : ProjectionBound s l L M) (hs : StrictMono s) (hN : SubBox N M) :
    OnLevel s l (projectTo s l N) ∧
    (∀ i, Set.BijOn (fun x : BinNode => x.take (s l)) (N i) (projectTo s l N i)) ∧
    (∀ d ≤ l, ∀ i, ∀ u : BinNode, u.length = s d →
      ((∃ x ∈ N i, u <+: x) ↔ ∃ z ∈ projectTo s l N i, u <+: z)) := by
  refine ⟨?_,fun i => ((h.unique i).mono (hN i)).bijOn_image,?_⟩
  · rintro i _ ⟨x,hx,rfl⟩
    rw [List.length_take,h.level i x (hN i hx),min_eq_left (hs.monotone h.bound)]
  · intro d hd i u hu
    constructor
    · rintro ⟨x,hx,hux⟩
      exact ⟨x.take (s l),⟨x,hx,rfl⟩,List.prefix_take_iff.2
        ⟨hux,hu.trans_le (hs.monotone hd)⟩⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,huz⟩
      exact ⟨x,hx,huz.trans (List.take_prefix _ _)⟩

#print axioms sampled_projection
#print axioms ProjectionBound.submatrix

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
