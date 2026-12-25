import IU1853SectionMatrices

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

variable {ι : Type} {a : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}
  {E : BinNode → ℕ → Prop} {k n m l : ℕ} {y : BinNode}
  {M : ι → Set BinNode} {r : ι → BinNode}

/-- Filling the gap between two scheduled levels extends every node
of the earlier level to one on the later level. -/
theorem Covers.mono (h : Covers a m M) (ha : StrictMono a) (hn : n ≤ m) :
    Covers a n M := by
  intro i u hu
  have hle : u.length ≤ a m := hu.trans_le (ha.monotone hn)
  obtain ⟨z,hz,hp⟩ := h i _ (padLevel_length hle)
  exact ⟨z,hz,(padLevel_prefix _ _).trans hp⟩

theorem CoversAbove.mono (h : CoversAbove a m r M) (ha : StrictMono a) (hn : n ≤ m) :
    CoversAbove a n r M := by
  intro i u hu hr
  have hle : u.length ≤ a m := hu.trans_le (ha.monotone hn)
  obtain ⟨z,hz,hp⟩ := h i _ (padLevel_length hle) (hr.trans (padLevel_prefix _ _))
  exact ⟨z,hz,(padLevel_prefix _ _).trans hp⟩

theorem Covers.level_le [Nonempty ι] (h : Covers a n M) (ha : StrictMono a)
    (hl : OnLevel a l M) : n ≤ l := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨z,hz,hp⟩ := h i (List.replicate (a n) false) (List.length_replicate ..)
  have he := hp.length_le
  rw [List.length_replicate,hl i z hz] at he
  exact ha.le_iff_le.1 he

theorem Bad.mono (h : Bad a P E k m y) (ha : StrictMono a) (hn : n ≤ m) :
    Bad a P E k n y := by
  obtain ⟨j,hj,he,X,hx,hc,hh⟩ := h
  exact ⟨j,hn.trans hj,he,X,hx,hc.mono ha hn,hh⟩

theorem Avoid.mono (h : Avoid a P E m r y) (ha : StrictMono a) (hn : n ≤ m) :
    Avoid a P E n r y := by
  obtain ⟨j,hj,he,X,hx,hc,hh⟩ := h
  exact ⟨j,hn.trans hj,he,X,hx,hc.mono ha hn,hh⟩

/-- A missing vector cone gives an avoiding matrix on the same eligible
level by restricting every factor to the corresponding cone. -/
theorem Bad.exists_avoid (h : Bad a P E k n y) :
    ∃ r ∈ vectorLevel a k, Avoid a P E n r y := by
  obtain ⟨j,hj,he,X,hx,hc,hh⟩ := h
  by_contra hnone
  apply hh
  intro p hp
  by_contra hmiss
  apply hnone
  let Y (i : ι) := {z ∈ X i | p i <+: z}
  refine ⟨p,hp,j,hj,he,Y,?_,?_,?_⟩
  · exact fun i z hz => hx i z hz.1
  · intro i u hu hpu
    obtain ⟨z,hz,huz⟩ := hc i u hu
    exact ⟨z,⟨hz,hpu.trans huz⟩,huz⟩
  · exact fun z hz hzy => hmiss ⟨z,fun i => (hz i).1,fun i => (hz i).2,hzy⟩

#print axioms Covers.mono
#print axioms CoversAbove.mono
#print axioms Covers.level_le
#print axioms Bad.mono
#print axioms Avoid.mono
#print axioms Bad.exists_avoid

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
