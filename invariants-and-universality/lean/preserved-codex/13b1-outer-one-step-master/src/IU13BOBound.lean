import IU13BOPowers

/-! A uniform finite-power bound for the literal words of the tree. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}
variable {a : Assignment} {e : Search.Enum} {v : ℕ → Second} {T Y : Z} {k : ℕ} {s : Stem}

theorem digit_layer (n i : ℕ) : digit i ∈ layer n := by
  induction n generalizing i with
  | zero => exact mem_omegaSet _
  | succ n ih =>
    rw [← width_eq]
    refine pool_iff.mpr ⟨?_,finite_image _⟩
    intro z m
    obtain ⟨j,rfl⟩ := mem_range.mp m
    exact ih _

theorem two_layer {x y : Z} {n : ℕ} (hx : x ∈ layer n) (hy : y ∈ layer n) :
    ({x,y} : Z) ∈ layer (n+1) := by
  refine pool_iff.mpr ⟨fun _ h => ?_,?_⟩
  · rcases mem_pair.mp h with rfl | rfl
    · exact hx
    · exact hy
  · let f : Bool → Z := fun b => if b then x else y
    have e : ({x,y} : Z) = range f := by
      apply ZFSet.ext
      intro z
      rw [mem_pair,mem_range]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨true,rfl⟩
        · exact ⟨false,rfl⟩
      · rintro ⟨b,rfl⟩
        cases b
        · exact .inr rfl
        · exact .inl rfl
    rw [e]
    exact finite_image _

theorem pair_layer {x y : Z} {n : ℕ} (hx : x ∈ layer n) (hy : y ∈ layer n) :
    pair x y ∈ layer (n+2) := by
  have u : ({x} : Z) ∈ layer (n+1) := by
    have e : ({x,x} : Z) = {x} := ZFSet.ext fun z => by rw [mem_pair,or_self,mem_singleton]
    rw [← e]
    exact two_layer hx hx
  exact two_layer u (two_layer hx hy)

theorem tab_layer {n m : ℕ} {w : Fin m → Z} (h : ∀ i, w i ∈ layer n) :
    tab m w ∈ layer (n+3) := by
  refine pool_iff.mpr ⟨?_,finite_image _⟩
  intro z hz
  obtain ⟨i,rfl⟩ := mem_range.mp hz
  exact pair_layer (digit_layer _ _) (h i)

theorem frame_layer (f : Frame k) : f.key ∈ layer 8 := by
  have p (i : Fin k) : pair (tape (f.x i)) (tape (f.y i)) ∈ layer 3 :=
    pair_layer (n := 1) (small_field (f.xsub i)) (small_field (f.ysub i))
  exact pair_layer (n := 6) (digit_layer _ _) (tab_layer (n := 3) p)

theorem bounded_words (tr : Tree a e v T) : T ⊆ layer 15 := by
  intro z hz
  rcases (tr _).mp hz with rfl | ⟨s,k,n,f,rfl,_⟩
  · simpa [digit] using digit_layer 15 0
  · have h : tag s k ∈ layer 13 :=
      pair_layer (n := 11) (digit_layer _ (number s)) (digit_layer _ k)
    have w := tab_layer (n := 8) (w := Frame.key ∘ f) (fun i => frame_layer (f i))
    exact pair_layer (n := 13) h (pair_layer (n := 11) (digit_layer _ n) w)

end IU13B.Outer
