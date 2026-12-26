import IU1083PriceTest

/-! The word tests at a bracket node. All occurrences of covers are
interpreted through a finite length and a quantifier over word codes. -/
noncomputable section
namespace IU1083.FO.Boundary
open IU1082 IUActualGroundForcing ZFSet Represented Numbers Text IU1083.Bracket Counts
variable {M L U : Z} {n : ℕ}

def HasCover (M U w : Z) := ∃ i ∈ M, Number i ∧
  ∀ v ∈ M, Prefix M w v → ∀ j ∈ M, Length v j → j ∉ i → Listed M U v

theorem cover_def (U w : Fin n) : Represented (fun M e => HasCover M (e U) (e w)) := by
  unfold HasCover
  apply Represented.some
  apply both
  · apply number_def
  apply every
  apply arr
  · apply prefix_def
  apply every
  apply arr
  · apply length_def
  apply arr
  · apply no
    apply member
  · apply listed_def

theorem cover_iff (b : Basic M) (w : Word) : HasCover M U (tag w) ↔ covers U w := by
  constructor
  · rintro ⟨_,_,⟨i,rfl⟩,h⟩
    refine ⟨i,fun v hv hi => (listed_iff b v).mp ?_⟩
    exact h _ (tag_in b v) ((prefix_iff b w v).mpr hv) _ (natural b _)
      ((length_tag v _).mpr rfl) (fun e => hi.not_gt (nat_lt.mp e))
  · rintro ⟨i,h⟩
    refine ⟨_,natural b i,⟨i,rfl⟩,?_⟩
    rintro _ _ p _ _ ⟨v,rfl,rfl⟩ k
    exact (listed_iff b v).mpr (h v ((prefix_iff b _ _).mp p) (le_of_not_gt (mt nat_lt.mpr k)))

def Leaf (M i L U : Z) := ∀ w ∈ M, ∀ j ∈ M, Length w j → i ∈ j →
  (Digit w i → HasCover M U w) ∧ (¬ Digit w i → HasCover M L w)

theorem leaf_def (i L U : Fin n) : Represented (fun M e => Leaf M (e i) (e L) (e U)) := by
  unfold Leaf
  apply every
  apply every
  apply arr
  · apply length_def
  apply arr
  · apply member
  apply both
  · apply arr
    · apply digit_def
    · apply cover_def
  apply arr
  · apply no
    apply digit_def
  · apply cover_def

theorem leaf_iff (b : Basic M) (i : ℕ) :
    Leaf M (nat i) L U ↔ ∀ w : Word, ∀ h : i < w.length,
        covers (if w[i] then U else L) w := by
  constructor
  · intro k w h
    have r := k _ (tag_in b w) _ (natural b _) ((length_tag w _).mpr rfl) (nat_lt.mpr h)
    split
    next e => exact (cover_iff b w).mp (r.1 ((digit_iff w h).mpr e))
    next e => exact (cover_iff b w).mp (r.2 (mt (digit_iff w h).mp e))
  · rintro k _ _ _ _ ⟨w,rfl,rfl⟩ hi
    have h := nat_lt.mp hi
    rw [digit_iff w h,cover_iff b,cover_iff b]
    cases e : w[i] <;> simpa [e] using k w h

def Inside (M U V : Z) := ∀ w ∈ U, w ∈ words → HasCover M V w

theorem inside_def (U V : Fin n) : Represented (fun M e => Inside M (e U) (e V)) := by
  unfold Inside
  apply allIn
  apply arr
  · apply word_def
  · apply cover_def

theorem inside_iff (b : Basic M) : Inside M L U ↔ inside L U := by
  constructor
  · exact fun h w hw => (cover_iff b _).mp (h _ hw (tag_mem w))
  · intro h w hw t
    obtain ⟨v,rfl⟩ := mem_range.mp t
    exact (cover_iff b _).mpr (h v hw)

def Inner (M f n L : Z) := ∀ w ∈ M, w ∈ words →
  (∀ i ∈ n, ∃ v ∈ M, pair i v ∈ f ∧ Listed M v w) → HasCover M L w

theorem inner_def (f k L : Fin n) : Represented (fun M e => Inner M (e f) (e k) (e L)) := by
  unfold Inner
  apply every
  apply arr
  · apply word_def
  apply arr
  · apply allIn
    apply Represented.some
    apply both
    · apply pairMem
    · apply listed_def
  · apply cover_def

theorem inner_iff (b : Basic M) {l : ℕ → Z} (hl : graph l ∈ M) (k : ℕ) :
    Inner M (graph l) (nat k) L ↔ finiteCover l k L := by
  constructor
  · intro h w p
    apply (cover_iff b _).mp
    apply h _ (tag_in b _) (tag_mem w)
    intro i hi
    obtain ⟨j,hj,rfl⟩ := in_nat hi
    exact ⟨_,Streams.graph_value b hl j,(mem_graph _ _ _).mpr rfl,
      (listed_iff b w).mpr (p _ hj)⟩
  · intro h w _ t p
    obtain ⟨v,rfl⟩ := mem_range.mp t
    apply (cover_iff b _).mpr
    apply h
    intro i hi
    obtain ⟨z,_,e,k⟩ := p _ (nat_lt.mpr hi)
    rw [(mem_graph _ _ _).mp e]
    exact (listed_iff b _).mp k

def Seq (M f : Z) := ∀ e ∈ f, ∃ i ∈ M, Number i ∧ ∃ v ∈ M, e = pair i v ∧
  ∀ w ∈ M, pair i w ∈ f → v = w

theorem seq_def (f : Fin n) : Represented (fun M e => Seq M (e f)) := by
  unfold Seq
  apply allIn
  apply Represented.some
  apply both
  · apply number_def
  apply Represented.some
  apply both
  · apply pairEq
  apply every
  apply arr
  · apply pairMem
  · apply equal

theorem seq_graph (b : Basic M) {s : ℕ → Z} (h : graph s ∈ M) : Seq M (graph s) := by
  intro e he
  obtain ⟨i,rfl⟩ := mem_range.mp he
  exact ⟨_,natural b i,⟨_,rfl⟩,_,Streams.graph_value b h i,rfl,fun _ _ => (mem_graph _ _ _).mp⟩

theorem graph_of_seq {f : Z} {s : ℕ → Z} (h : Seq M f) (u : ∀ i, s i ∈ M)
    (k : ∀ i, pair (nat i) (s i) ∈ f) : f = graph s := by
  apply ZFSet.ext
  intro z
  rw [graph,mem_range]
  constructor
  · intro hz
    obtain ⟨_,_,⟨i,rfl⟩,_,_,rfl,t⟩ := h z hz
    exact ⟨i,congrArg _ (t _ (u i) (k i)).symm⟩
  · rintro ⟨i,rfl⟩
    exact k i

end IU1083.FO.Boundary
