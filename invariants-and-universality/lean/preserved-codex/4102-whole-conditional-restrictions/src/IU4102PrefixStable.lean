import IU4102OpenPair
import IU4102HighHybrid
import IU4102HighLift
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o N X p u v k i j l c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ S g e : V}

/-- Any two valid diagrams with the same respective raw prefixes
as a chart output remain in its range. -/
structure PrefixStable (w I z o N X V₀ V₁ l : V) : Prop extends OpenPair w I z o N X V₀ V₁ where
  extend : ∀ s A B Y Z, val V₀ s A → val V₁ s B → Y ∈ X → Z ∈ X →
    RawBelow A Y l → RawBelow B Z l → ∃ r, val V₀ r Y ∧ val V₁ r Z

theorem OpenTypedChart.stable (hl : ord l) (kl : k ∈ l) (il : i ∈ l) (jl : j ∈ l)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) :
    PrefixStable w I z o N X V₀ V₁ l := by
  refine ⟨⟨full.graphs,full.keep,?_⟩,?_⟩
  · intro s Y Z r Y' Z' d sy sz ry rz dw ny nz
    obtain ⟨dy,dz,ok⟩ := (full.exactRange _ _).mp ⟨_,ry,rz⟩
    exact full.reopen _ _ _ _ _ _ sy sz dy dz ok dw ny nz
  intro s A B Y Z sa sb yx zx ay bz
  have old := ((full.exactRange _ _).mp ⟨s,sa,sb⟩).2.2
  have act : ∀ r, r = k ∨ r = i ∨ r = j → r ∈ l := by
    rintro r (rfl|rfl|rfl)
    · exact kl
    · exact il
    exact jl
  refine (full.exactRange _ _).mpr ⟨yx,zx,old.withNewCommonPrefix
    (fun r h => ay r (act r h)) (fun r h => bz r (act r h)) ?_⟩
  intro r rk f
  have rl := hl.1 _ kl _ rk
  exact (ay _ rl f).symm.trans ((old.1 _ rk f).trans (bz _ rl f))

theorem IndependentChart.stable (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S g V₀ V₁)
    (ka : sub k a) (kl : sub k l) : PrefixStable w I z o N X V₀ V₁ l := by
  have cover := pair'.coverage H hw num bank chart mask ka
  refine ⟨⟨pair'.graphs,?_,?_⟩,?_⟩
  · intro s Y Z r Y' Z' d sy sz ry rz dw sr
    exact pair'.nearPair H hw num bank chart sy sz ry rz dw sr
  · intro s Y Z r Y' Z' d sy sz ry rz dw ny nz
    obtain ⟨dy,dz,ok⟩ := (cover _ _).mp ⟨_,ry,rz⟩
    exact pair'.reopen H hw num bank chart mask ka sy sz dy dz ok dw ny nz
  intro s A B Y Z sa sb yx zx ay bz
  have old := ((cover _ _).mp ⟨s,sa,sb⟩).2.2
  exact (cover _ _).mpr ⟨yx,zx,fun r rk f =>
    (ay _ (kl r rk) f).symm.trans ((old _ rk f).trans (bz _ (kl r rk) f))⟩

#print axioms OpenTypedChart.stable
#print axioms IndependentChart.stable
end IU4102.Native
