import IU4102PrefixStable
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o N X k i j l c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ : V}

/-- Independent tail replacement with a different fixed prefix on
each endpoint of a pair chart. -/
structure UnequalStable (w I z o N X V₀ V₁ l m : V) : Prop extends OpenPair w I z o N X V₀ V₁ where
  extend : ∀ s A B Y Z, val V₀ s A → val V₁ s B → Y ∈ X → Z ∈ X →
    RawBelow A Y l → RawBelow B Z m → ∃ r, val V₀ r Y ∧ val V₁ r Z

theorem PrefixStable.unequal (stable : PrefixStable w I z o N X V₀ V₁ l) :
    UnequalStable w I z o N X V₀ V₁ l l :=
  ⟨stable.toOpenPair,stable.extend⟩

/-- An injective right extra label has singleton groups. Its row at
j may vary while the remaining constraints still read literal rows. -/
theorem OpenTypedChart.unequal (hl : ord l) (kl : k ∈ l) (il : i ∈ l) (jl : j ∈ l)
    (hj : ord j) (kj : k ∈ j) (ij : i ∈ j) (inj' : inj e₀)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) :
    UnequalStable w I z o N X V₀ V₁ l j := by
  refine ⟨(full.stable hl kl il jl).toOpenPair,?_⟩
  intro s A B Y Z sa sb yx zx ay bz
  obtain ⟨_,_,pre,share,one,two,cross,extra,_⟩ := (full.exactRange _ _).mp ⟨s,sa,sb⟩
  refine (full.exactRange _ _).mpr ⟨yx,zx,?_,?_,?_,?_,?_,?_,?_⟩
  · intro r rk f
    exact (ay r (hl.1 _ kl _ rk) f).symm.trans ((pre _ rk f).trans (bz r (hj.1 _ kj _ rk) f))
  · simpa only [SharedData,rel,ay k kl,bz k kj] using share
  · simpa only [ClassBits,LinkBit,rel,ay i il] using one
  · simpa only [ClassBits,LinkBit,rel,bz i ij] using two
  · simpa only [CrossBits,LinkBit,rel,ay i il,bz i ij] using cross
  · simpa only [ExtraBits,LinkBit,rel,ay j jl] using extra
  rintro m n _ ⟨b,mb,nb⟩ _
  cases inj' m n b mb nb
  exact Iff.rfl

#print axioms PrefixStable.unequal
#print axioms OpenTypedChart.unequal
end IU4102.Native
