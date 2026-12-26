import IU1077Alternating

set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Function Set Subgroup
variable {G D : Type} [Group G] [Group D]

/-- A torsion image of a virtually cyclic subgroup is finite. -/
theorem finite_elementary_image (p : G →* D) (H : Subgroup G)
    (he : ∃ g : H, (zpowers g).FiniteIndex) (ht : ∀ x : D, IsOfFinOrder x) :
    Finite (H.map p) := by
  obtain ⟨g,hg⟩ := he
  have hi := Subgroup.FiniteIndex.map_of_surjective (zpowers g) (p.subgroupMap_surjective H)
  rw [MonoidHom.map_zpowers] at hi
  have ho : IsOfFinOrder (p.subgroupMap H g) := by
    obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht (p g.val))
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext h⟩
  exact (finite_iff_finite_and_finiteIndex _).mpr ⟨ho.finite_zpowers,hi⟩

namespace Choices
variable {W : Alphabet G} (c : Choices W)

theorem listed (hl : Surjective c.list) {K : Subgroup c.tower.Limit} (hk : K.FG) :
    ∃ n, K = (c.H n).map c.tower.toLimit := by
  obtain ⟨S,hS,hs⟩ := (Subgroup.fg_iff K).mp hk
  have hsur : Surjective c.tower.toLimit := QuotientGroup.mk'_surjective _
  let T := surjInv hsur '' S
  have ht : T.Finite := hs.image _
  obtain ⟨n,hn⟩ := hl ht.toFinset.toList
  have he : {g | g ∈ c.list n} = T := by
    ext g
    simp only [hn,mem_ofPred_eq,Finset.mem_toList,ht.mem_toFinset]
  refine ⟨n,?_⟩
  rw [H,he,MonoidHom.map_closure]
  have him : c.tower.toLimit '' T = S := by
    rw [show T = _ from rfl,image_image]
    simp only [surjInv_eq,image_id']
  rw [him,hS]

/-- This yields local finiteness of a proper subgroup. The additional
argument excluding infinite locally finite subgroups is separate. -/
theorem fg_proper (hl : Surjective c.list)
    (ht : ∀ x : c.tower.Limit, IsOfFinOrder x)
    (he : ∀ n, c.force n = none → ∃ g : (c.H n).map (c.intermediate n).π,
       (zpowers g).FiniteIndex)
    (K : Subgroup c.tower.Limit) (hk : K.FG) (hp : K ≠ ⊤) : Finite K := by
  obtain ⟨n,rfl⟩ := c.listed hl hk
  have hn : c.force n = none := by
    by_contra h
    exact hp (c.forced n h)
  have hs : (c.intermediate n).N ≤ c.tower.total := by
    intro g hg
    refine ⟨2*n+1,?_⟩
    change g ∈ (c.stage (2*n+1)).N
    rw [stage_odd]
    exact hg
  let p : (c.intermediate n).Q →* c.tower.Limit :=
    QuotientGroup.map _ _ (MonoidHom.id _) hs
  have hf := finite_elementary_image p _ (he n hn) ht
  rw [map_map] at hf
  exact hf

end Choices
end
end IU1077
