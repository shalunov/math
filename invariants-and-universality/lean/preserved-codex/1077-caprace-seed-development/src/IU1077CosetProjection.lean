import IU1077ChamberTypes
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup

variable {G L : Type} [Group G] [Group L]

def sendCoset {H : Subgroup G} {K : Subgroup L} (f : G →* L)
    (h : ∀ g ∈ H, f g ∈ K) : G ⧸ H → L ⧸ K :=
  Quotient.lift (fun g => QuotientGroup.mk (f g)) (fun x y he =>
    QuotientGroup.eq.mpr (by
      rw [← map_inv,← map_mul]
      exact h _ ((QuotientGroup.leftRel_apply).mp he)))

theorem sendCoset_equivariant {H : Subgroup G} {K : Subgroup L} (f : G →* L)
    (h : ∀ g ∈ H, f g ∈ K) (g : G) (x : G ⧸ H) :
    sendCoset f h (g • x) = f g • sendCoset f h x := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
  change (QuotientGroup.mk (f (g*u)) : L ⧸ K) = QuotientGroup.mk (f g * f u)
  rw [map_mul]

def down (H : Subgroup E) : E ⧸ H → Q ⧸ H.map ρ :=
  sendCoset ρ (fun g hg => ⟨g,hg,rfl⟩)

theorem down_onto (H : Subgroup E) : Surjective (down H) := by
  intro x
  obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨u,rfl⟩ := onto_ρ v
  exact ⟨QuotientGroup.mk u,rfl⟩

theorem down_orbit (H : Subgroup E) (u v : E ⧸ H) :
    down H u = down H v ↔ MulAction.orbitRel Seed (E ⧸ H) u v := by
  rw [MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  constructor
  · obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective v
    intro he
    change (QuotientGroup.mk (ρ x) : Q ⧸ H.map ρ) = QuotientGroup.mk (ρ y) at he
    obtain ⟨z,hz,he⟩ := QuotientGroup.eq.mp he
    have hs : x*z*y⁻¹ ∈ Seed := (mem_seed _).mpr (by
      rw [map_mul,map_mul,map_inv,he,mul_inv_cancel_left,mul_inv_cancel])
    refine ⟨⟨_,hs⟩,?_⟩
    change (QuotientGroup.mk (x*z*y⁻¹*y) : E ⧸ H) = QuotientGroup.mk x
    rw [inv_mul_cancel_right,QuotientGroup.mk_mul_of_mem _ hz]
  rintro ⟨g,rfl⟩
  change down H (g.val • v) = _
  have ha : down H (g.val • v) = ρ g.val • down H v :=
    sendCoset_equivariant (H := H) (K := H.map ρ) ρ (fun y hy => ⟨y,hy,rfl⟩) g.val v
  rw [ha,(mem_seed _).mp g.property,one_smul]

def orbitCosets (H : Subgroup E) :
    MulAction.orbitRel.Quotient Seed (E ⧸ H) ≃ (Q ⧸ H.map ρ) :=
  let F := Quotient.lift (s := MulAction.orbitRel Seed (E ⧸ H))
    (down H) (fun u v h => (down_orbit H u v).mpr h)
  Equiv.ofBijective F (by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with
      | _ x =>
        induction y using Quotient.inductionOn with
        | _ y => exact fun he => Quotient.sound ((down_orbit H x y).mp he)
    intro q
    obtain ⟨x,rfl⟩ := down_onto H q
    exact ⟨Quotient.mk _ x,rfl⟩)

theorem orbit_mk (H : Subgroup E) (u : E) :
    orbitCosets H (Quotient.mk _ (QuotientGroup.mk u)) = QuotientGroup.mk (ρ u) := rfl

theorem unique_deck {v : V} {H : Subgroup E} (h : H ≤ v.K) {u w : E ⧸ H}
    (he : down H u = down H w) : ∃! g : Seed, g • w = u := by
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp ((down_orbit H u w).mp he))
  refine ⟨g,hg,?_⟩
  intro t ht
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective w
  symm
  apply inv_mul_eq_one.mp
  exact Subtype.ext (seed_free h (g⁻¹*t).property (c := x) (by
    change (g⁻¹*t) • (QuotientGroup.mk x : E ⧸ H) = _
    rw [mul_smul,ht,← hg,inv_smul_smul]))

end
end IU1077.Cap.Development
