import IU1853Pullback
import IU1853LeafTransfer

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

/-- Return the normalized positive product to the original schedule.
Every first-level word in the last coordinate extends to the first
selected level. In all other coordinates the route covers every
first-level word by realizing its entire immediate block of bits. -/
theorem lift_normalized {ι : Type} [Finite ι] [Nonempty ι] (ih : OneHD ι)
    {s : ℕ → ℕ} (hs : StrictMono s) (h0 : s 0 = 0)
    {P : (ι → BinNode) → BinNode → Prop} (hno : NoAvoidProduct s s P)
    (R : Route ι s)
    (hp : Normalized R.a (s ∘ R.L) (fun z y => P (fun i => R.push i (z i)) y)) :
    ∃ (M : ι → Set BinNode) (Y : Set BinNode), OnTree s M ∧ Covers s 1 M ∧
      (∀ y ∈ Y, InTree s y) ∧
      (∀ u : BinNode, u.length = s 1 → ∃ y ∈ Y, u <+: y) ∧
      ∀ y ∈ Y, ∀ z, InProduct M z → P z y := by
  obtain ⟨N,Y,ht,hc,hY,hd,hpos⟩ :=
    normalized_positive ih R.ha R.a0 (hs.comp R.hL) hp (R.pull_no hs hno)
  obtain ⟨ht',hc'⟩ := R.push_cover h0 ht hc
  refine ⟨fun i => R.push i '' N i,Y,ht',hc',?_,?_,?_⟩
  · intro y hy
    obtain ⟨j,hj⟩ := hY y hy
    exact ⟨R.L j,hj⟩
  · intro u hu
    have hle : u.length ≤ s (R.L 1) := hu.trans_le (hs.monotone (R.hL.id_le 1))
    obtain ⟨y,hy,huy⟩ := hd _ (padLevel_length hle)
    exact ⟨y,hy,(padLevel_prefix _ _).trans huy⟩
  · intro y hy z hz
    choose w hw he using hz
    rw [← funext he]
    exact hpos y hy w hw

#print axioms lift_normalized

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
