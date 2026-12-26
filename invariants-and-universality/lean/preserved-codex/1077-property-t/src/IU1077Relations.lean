import IU1077Words

set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Function Subgroup Set

/-- Each round takes place on a quotient of the original group. -/
structure Level (G : Type) [Group G] where
  N : Subgroup G
  normal : N.Normal

namespace Level
variable {G : Type} [Group G] (L : Level G)

instance isNormal : L.N.Normal := L.normal
abbrev Q := G ⧸ L.N
abbrev π : G →* L.Q := QuotientGroup.mk' _
def add (R : Set L.Q) : Level G :=
  ⟨(normalClosure R).comap L.π,normal_comap _⟩

theorem le_add (R : Set L.Q) : L.N ≤ (L.add R).N := by
  intro g hg
  change L.π g ∈ normalClosure R
  rw [show L.π g = 1 from (QuotientGroup.eq_one_iff _).mpr hg]
  exact one_mem _

def next (R : Set L.Q) : L.Q →* (L.add R).Q :=
  QuotientGroup.map _ _ (MonoidHom.id G) (L.le_add R)

theorem next_onto (R : Set L.Q) : Surjective (L.next R) := by
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (L.add R).N x
  exact ⟨L.π g,rfl⟩

theorem next_ker (R : Set L.Q) : (L.next R).ker = normalClosure R := by
  ext x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective L.N x
  rw [MonoidHom.mem_ker]
  exact QuotientGroup.eq_one_iff (N := (L.add R).N) g

def roundEquiv (R : Set L.Q) : (L.Q ⧸ normalClosure R) ≃* (L.add R).Q :=
  (QuotientGroup.quotientMulEquivOfEq (L.next_ker R).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (L.next_onto R))

theorem kills {R : Set L.Q} {w : L.Q} (hw : w ∈ R) : L.next R w = 1 := by
  rw [← MonoidHom.mem_ker,next_ker]
  exact subset_normalClosure hw

theorem unchanged : (L.add ∅).N = L.N := by
  apply le_antisymm _ (L.le_add ∅)
  intro g hg
  have h0 : normalClosure (∅ : Set L.Q) ≤ ⊥ := normalClosure_le_normal (empty_subset _)
  exact (QuotientGroup.eq_one_iff _).mp (mem_bot.mp (h0 hg))

/-- In the infinite-order branch w represents the selected cyclic
generator, not necessarily the enumerated element g. -/
def powerWords (g w : G) (m : ℕ) : Set L.Q :=
  if IsOfFinOrder (L.π g) then ∅ else {L.π w ^ m}
def odd (g w : G) (m : ℕ) := L.add (L.powerWords g w m)

theorem odd_torsion (g w : G) (m : ℕ) (hm : 0 < m)
    (hroot : ¬ IsOfFinOrder (L.π g) →
      ∃ n : ℕ, 0 < n ∧ (L.π g)^n ∈ zpowers (L.π w)) :
    IsOfFinOrder ((L.odd g w m).π g) := by
  let f := L.next (L.powerWords g w m)
  change IsOfFinOrder (f (L.π g))
  by_cases h : IsOfFinOrder (L.π g)
  · exact f.isOfFinOrder h
  obtain ⟨n,hn,k,hk⟩ := hroot h
  have hpow : f (L.π w)^m = 1 := by
    rw [← map_pow]
    exact L.kills (by rw [powerWords,ite_eq_right_of_eq_false _ _ (eq_false h)]; exact rfl)
  apply IsOfFinOrder.of_pow _ hn.ne'
  rw [← map_pow,← hk,map_zpow]
  exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,hpow⟩).zpow

/-- A word in the original finitely generated subgroup is given for
each alphabet letter. The quotient identifies that letter with this word. -/
def forceWords (W : Alphabet G) (H : Subgroup G) (u : W.S → H) : Set L.Q :=
  range fun s : W.S => L.π s.val * (L.π (u s).val)⁻¹

theorem finite_force (W : Alphabet G) (H : Subgroup G) (u : W.S → H) :
    (L.forceWords W H u).Finite := by
  have := W.finite.to_subtype
  exact finite_range _

theorem force_image (W : Alphabet G) (H : Subgroup G) (u : W.S → H) :
    H.map (L.add (L.forceWords W H u)).π = ⊤ := by
  let P := (L.add (L.forceWords W H u)).π
  have hp : Surjective P := QuotientGroup.mk'_surjective _
  have he : W.S ⊆ (H.map P).comap P := by
    intro s hs
    refine ⟨(u ⟨s,hs⟩).val,(u ⟨s,hs⟩).property,?_⟩
    have hh := L.kills (R := L.forceWords W H u)
      (mem_range_self (f := fun a : W.S => L.π a.val * (L.π (u a).val)⁻¹) ⟨s,hs⟩)
    rw [map_mul,map_inv] at hh
    exact (eq_of_mul_inv_eq_one hh).symm
  have hle := (closure_le _).mpr he
  rw [W.generates] at hle
  apply Subgroup.eq_top_iff' _ |>.mpr
  intro x
  obtain ⟨g,rfl⟩ := hp x
  exact hle (mem_top g)
end Level
end
end IU1077
