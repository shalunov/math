import IU892DAvoidPoint
import IU892DAvoidFractions

/-! The simultaneous avoidance point transfers the fraction hypothesis
to nonmeager acceptance sections at exactly the same positions. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c J F A B s t U H d f i j k n m a b x y z u E l r p q P G R : M}

/-- Positionwise transfer for a bank already restricted to a fixed prefix.
Each entry of B accepts x whenever the corresponding set in A has
nonmeager intersection with U. -/
theorem category_fraction (Z : ZF M) (hw : Omega w) (ad : AD w)
    (hc : CantorSpace c w) (hA : BankAt A w) (hs : Word s w) (hU : Cylinder U s c)
    (good : ∃ e, MeagerIn e c w ∧ ∀ y, y ∈ₘ c → ¬ y ∈ₘ e → LimitAt A y w)
    (positions : ∀ j k l, ListAt A j k l →
      ∃ f b, ListAt B j k f ∧ b ∈ₘ w ∧ Graph l b ∧ Graph f b ∧
        ∀ i E, Get l i E →
          (∃ a, (∀ v, v ∈ₘ a ↔ v ∈ₘ U ∧ v ∈ₘ E) ∧ ¬ MeagerIn a c w) →
          ∃ D, Get f i D ∧ x ∈ₘ D) : LimitAt B x w := by
  obtain ⟨y,_,hlim,havoid⟩ := category_avoid Z hw ad hc hA hs hU good
  apply hlim.of_positions Z hw
  intro j k l hl
  obtain ⟨f,b,hf,hb,gl,gf,he⟩ := positions j k l hl
  exact ⟨f,b,hf,hb,gl,gf,fun i E hE hy => he i E hE (havoid j k i l E hl hE hy)⟩

/-- The actual ReadBank keeps all indices. Here the implication on
accepting positions is proved directly from its acceptance formula. -/
theorem ReadBank.category_limit (Z : ZF M) (hw : Omega w) (ad : AD w)
    (hc : CantorSpace c w) (hA : BankAt A w) (hs : Word s w) (hU : Cylinder U s c)
    (hz : EmptySet z) (hx : x ∈ₘ H) (read : ReadBank A B z t u U H c w)
    (good : ∃ e, MeagerIn e c w ∧ ∀ y, y ∈ₘ c → ¬ y ∈ₘ e →
      ∃ r, HasBoth t x y r ∧ LimitAt A r w) : LimitAt B x w := by
  obtain ⟨_,r,_,_,hlim,havoid⟩ := Avoid.point Z hw ad hc hA hs hU hz u good
  apply hlim.of_positions Z hw
  rintro j k l ⟨f,hf,hl⟩
  obtain ⟨g,hg⟩ := read.1.2.1 j (hA.1.domain hf)
  have levels := read.2 j f g hf hg
  obtain ⟨m,hm⟩ := levels.1.2.1 k ((hA.2.1 _ _ hf).domain hl)
  obtain ⟨b,hb,_,gl,gm,hr⟩ := levels.2 k l m hl hm
  refine ⟨m,b,⟨g,hg,hm⟩,hb,gl,gm,fun i E hE he => ?_⟩
  obtain ⟨a,ha⟩ := gm.2.1 i (gl.domain hE)
  exact ⟨a,ha,((hr i E a hE ha) x).mpr ⟨hx,havoid j k i l E ⟨f,hf,hl⟩ hE he⟩⟩

/-- For a bank of sets of the last variable alone, build the transformed
bank on a singleton prefix domain. Membership at its only point is
equivalent to nonmeagerness in U, at every position of every list. -/
theorem category_fraction_bank (Z : ZF M) (hw : Omega w) (ad : AD w)
    (hc : CantorSpace c w) (hA : BankAt A w) (hs : Word s w) (hU : Cylinder U s c)
    (x : M) (good : ∃ e, MeagerIn e c w ∧ ∀ y, y ∈ₘ c → ¬ y ∈ₘ e → LimitAt A y w) :
    ∃ B, BankAt B w ∧ LimitAt B x w ∧ ∀ j k l, ListAt A j k l →
      ∃ f b, ListAt B j k f ∧ b ∈ₘ w ∧ Graph l b ∧ Graph f b ∧
        ∀ i E D, Get l i E → Get f i D →
          (x ∈ₘ D ↔ ∃ a, (∀ v, v ∈ₘ a ↔ v ∈ₘ U ∧ v ∈ₘ E) ∧ ¬ MeagerIn a c w) := by
  obtain ⟨z,hz⟩ := Z.empty
  obtain ⟨t,ht⟩ := Avoid.projection Z x c
  obtain ⟨H,hH⟩ := Z.sing x
  have hx := (hH x).mpr rfl
  obtain ⟨B,hB,read⟩ := read_bank Z hw hA z t z U H c
  obtain ⟨e,he,hgood⟩ := good
  have hlim := read.category_limit Z hw ad hc hA hs hU hz hx
    ⟨e,he,fun y hy h => ⟨y,(ht y y hy).mpr rfl,hgood y hy h⟩⟩
  refine ⟨B,hB,hlim,?_⟩
  rintro j k l ⟨f,hf,hl⟩
  obtain ⟨g,hg⟩ := read.1.2.1 j (hA.1.domain hf)
  have levels := read.2 j f g hf hg
  obtain ⟨m,hm⟩ := levels.1.2.1 k ((hA.2.1 _ _ hf).domain hl)
  obtain ⟨b,hb,_,gl,gm,hr⟩ := levels.2 k l m hl hm
  refine ⟨m,b,⟨g,hg,hm⟩,hb,gl,gm,fun i E D hE hD => ?_⟩
  have sec (a : M) : TestSection a z t z E x U ↔ (∀ v, v ∈ₘ a ↔ v ∈ₘ U ∧ v ∈ₘ E) := by
    have pair (v : M) (hv : v ∈ₘ U) : AcceptedPair z t z E x v ↔ v ∈ₘ E := by
      have hv' := ((hU v).mp hv).1
      constructor
      · rintro ⟨r,hr,⟨_,he⟩|⟨h,_⟩⟩
        · exact (ht v r hv').mp hr ▸ he
        · exact (h hz).elim
      · exact fun h => ⟨v,(ht v v hv').mpr rfl,.inl ⟨hz,h⟩⟩
    unfold TestSection
    exact forall_congr' fun v => iff_congr Iff.rfl (and_congr_right (pair v))
  rw [hr i E D hE hD x]
  constructor
  · rintro ⟨_,a,ha,hm⟩
    exact ⟨a,(sec a).mp ha,hm⟩
  · rintro ⟨a,ha,hm⟩
    exact ⟨hx,a,(sec a).mpr ha,hm⟩

#check category_fraction
#check ReadBank.category_limit
#check category_fraction_bank
#print axioms category_fraction
#print axioms ReadBank.category_limit
#print axioms category_fraction_bank
end IU.SmallTests
