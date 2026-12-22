module

public import Transition

@[expose] public section

open Set MeasureTheory Function

namespace InvariantsUniversality.HKLSuccessor

open HKLColoring HKLTerminal

/-- At level zero the actual head set includes every live point in
the image of the point decoder. There are no old wire equations. -/
theorem mem_zero_headSet_of_point {X : Type*} {D : Diagram X} {p : Global 0}
    {F : Setoid X} {Y : Set X} (z : Baire) (hz : D.point z ∈ Y) :
    D.point z ∈ HeadSet D p F Y false := by
  let l : Local D 0 := ⟨fun _ => z,Empty.elim,fun w => Empty.elim w⟩
  exact ⟨l,⟨fun _ j => Fin.elim0 j,fun w => Empty.elim w,
    fun _ _ => F.refl _,fun _ => hz⟩,rfl⟩

/-- The exact terminal-zero finish of Miller's local coloring alternative.
The decoder need cover only the domain of G, not every ambient point.
All previously assigned colors remain and the total extension uses only
one extra color on the live set. -/
theorem exists_total_coloring_of_zero_terminal
    {X C : Type*} [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace C]
    {D : Diagram X} {E : Setoid X} {G : Set (X × X)}
    (P : Context D E G) (old : State (C := C) E G) (p : Global 0)
    (ht : Terminal D p old.coarse old.live)
    (hdom : ∀ x, (∃ y, (x,y) ∈ G) → ∃ z, D.point z = x) :
    ∃ f : X → C ⊕ ℕ, Measurable f ∧
      (∀ x y, old.coarse x y → (x,y) ∈ G → f x ≠ f y) ∧
      (∀ x : ↥(old.liveᶜ), f x.val = Sum.inl (old.color.value x)) ∧
      ∀ x ∈ old.live, f x = Sum.inr 0 := by
  have hYI (x : X) (hx : x ∈ old.live) (y : X) (hy : y ∈ old.live)
      (h : (x,y) ∈ graphOf old.coarse ∩ G) : False := by
    obtain ⟨a,ha⟩ := hdom x ⟨y,h.2⟩
    obtain ⟨b,hb⟩ := hdom y ⟨x,P.symmetricG x y h.2⟩
    have hXh : x ∈ HeadSet D p old.coarse old.live false :=
      ha ▸ mem_zero_headSet_of_point a (ha.symm ▸ hx)
    have hYh : y ∈ HeadSet D p old.coarse old.live false :=
      hb ▸ mem_zero_headSet_of_point b (hb.symm ▸ hy)
    exact terminal_even_heads_independent (P.evenHead 0 rfl) (P.evenRange 0 rfl) ht
      x hXh y hYh h.1 h.2
  let B (_ : ℕ) := old.live
  obtain ⟨step⟩ := exists_cumulative_coloring old.liveBorel B (fun _ => old.liveBorel)
    (fun _ x hx y hy => hYI x hx y hy) old.color
  let all (x : X) : ↥((liveAfter old.live B)ᶜ) :=
    ⟨x,fun h => h.2 (mem_iUnion.mpr ⟨0,h.1⟩)⟩
  let f (x : X) := step.next.value (all x)
  refine ⟨f,step.next.measurable_value.comp (measurable_id.subtype_mk),?_,?_,?_⟩
  · exact fun x y hxy hG => step.next.proper (all x) (all y) ⟨hxy,hG⟩
  · intro x
    exact step.oldExact x
  · intro x hx
    obtain ⟨k,_,hmin,hcol⟩ := step.freshExact (all x) hx
    have hk : k = 0 := by
      by_contra hn
      exact hmin 0 (Nat.pos_of_ne_zero hn) hx
    exact hcol.trans (congrArg Sum.inr hk)

end InvariantsUniversality.HKLSuccessor

end

