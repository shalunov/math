import Joint
import MenuProduct
import CompactLimit
import Correction
import PeterWeyl
import Stability

/-!
# Theorem 17.10.1 of Invariants and Universality

Both host classes use the given compatible bi-invariant metrics bounded by one.
All final arrows are isometric group homomorphisms from guests to hosts.
-/
namespace IU17101

/-- Choose the compact quotient, the corrected metric and the accuracy
before considering any of the nearby groups or their Borel maps. -/
theorem local_contractions : LocalContractions := by
  intro K hK ε he
  obtain ⟨Q, hQ, hlin, p, hp, hd⟩ := linear_quotient peter_weyl K (ε / 4) (by positivity)
  obtain ⟨R, hR, j, a, ha, hj, hcorr⟩ := correct Q hlin (ε / 4) (by positivity)
  let t := min (ε / 8) (a / 4)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have hte : t ≤ ε / 8 := min_le_left _ _
  have hta : t ≤ a / 4 := min_le_right _ _
  obtain ⟨δ, hδ, hs⟩ := stable Q hlin t ht
  refine ⟨⟨R, hR⟩, min δ t, lt_min hδ ht, ?_⟩
  intro G hG f hf hdist hmul
  have hm (x y : G) : dist ((p ∘ f) (x * y)) ((p ∘ f) x * (p ∘ f) y) < δ := by
    simp only [Function.comp_apply, ← map_mul]
    exact (hd _ _).1.trans_lt ((hmul x y).trans_le (min_le_left _ _))
  obtain ⟨g, hg⟩ := hs G hG (p ∘ f) (hp.borel_measurable.comp hf) hm
  have hg' (x : G) : dist (g x) (p (f x)) < t := hg x
  have hdist' (x y : G) := abs_sub_lt_iff.mp ((hdist x y).trans_le (min_le_right _ _))
  have hu (x y : G) : dist (g x) (g y) ≤ dist x y + a := by
    linarith only [dist_triangle4_right (g x) (g y) (p (f x)) (p (f y)), hg' x, hg' y,
      (hd (f x) (f y)).1, (hdist' x y).1, hta, ha]
  refine ⟨j.toMonoidHom.comp g, fun x y => ⟨hcorr G g hu x y, ?_⟩⟩
  change dist x y ≤ dist (j (g x)) (j (g y)) + ε
  linarith only [dist_triangle4_left (g x) (g y) (p (f x)) (p (f y)), hg' x, hg' y,
    (hd (f x) (f y)).2, (hdist' x y).2, hte, he, hj (g x) (g y)]

theorem compact_positive (C : Set MG) (hc : C ⊆ Comp) (ht : UniformTB C) : CommonHost C :=
  host_of_menus (local_to_menus local_contractions (fun _ h => hc h) ht)

theorem common_iff_uniform (C : Set MG) (hc : C ⊆ Comp) : CommonHost C ↔ UniformTB C :=
  ⟨commonHost_uniform, compact_positive C hc⟩

theorem compact_joint : Joint Comp dominatingNumber :=
  compact_joint_of_common compact_positive

/-- The three clauses of the printed theorem, jointly and unconditionally. -/
theorem printed_17_10_1 : Printed17101 :=
  ⟨common_iff_uniform, compact_joint, locally_compact_joint⟩

end IU17101
