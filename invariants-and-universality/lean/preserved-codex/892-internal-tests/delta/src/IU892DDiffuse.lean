import IU892DFailure
import IU892DThin
import IU892DIsolate
import IU892DRegularity

/-! The outstanding game is localized to a positive closed set with
uniformly small cylinders. Every point on it has zero mass under the original law. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c r f g h q i j k m n x y z a b s t u v o d mu G F : M}


def NoPointMass (mu k c w : M) : Prop :=
  ∀ x s, x ∈ₘ k → Singleton s x → NullBorel mu s c w

def Fine (mu k w : M) : Prop :=
  ∀ d, d ∈ₘ w → ∃ n, n ∈ₘ w ∧
    ∀ s v, Word s w → Graph s n → Cylinder v s k → Budget mu v d

theorem failure_diffuse (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (ha : Sub a c) (bad : ¬ Completed mu a c w) :
    ∃ k, Closed k c w ∧ ¬ NullBorel mu k c w ∧ NoPointMass mu k c w ∧ Fine mu k w ∧
      ∀ v, Closed v c w → Sub v k → (Sub v a ∨ DisjointIn v a) → NullBorel mu v c w := by
  obtain ⟨k,hk,hpos,hn⟩ := failure_carrier Z hw ad hc hm ha bad
  have hd : NoPointMass mu k c w := by
    intro x s hx hs
    refine hn s (singleton_closed Z hw hc (hk.1 x hx) hs)
      (fun y hy => ((hs y).mp hy).symm ▸ hx) ?_
    by_cases h : x ∈ₘ a
    · exact .inl (fun y hy => ((hs y).mp hy).symm ▸ h)
    · exact .inr (fun y hy h' => h (((hs y).mp hy) ▸ h'))
  exact ⟨k,hk,hpos,hd,fun _ h => thin_bins Z hw hc hm (closed_borel Z hw hc hk) hd h,hn⟩

/-- A conditional use of precisely the missing positive monochrome piece. -/
theorem completed_of_closed_pieces (Z : ZF M) (hw : Omega w) (ad : AD w)
    (hc : CantorSpace c w) (hm : Probability mu c w) (ha : Sub a c)
    (pieces : ∀ k, Closed k c w → ¬ NullBorel mu k c w → NoPointMass mu k c w → Fine mu k w →
      ∃ v, Closed v c w ∧ Sub v k ∧ (Sub v a ∨ DisjointIn v a) ∧ ¬ NullBorel mu v c w) :
    Completed mu a c w := by
  by_contra h
  obtain ⟨k,hk,hp,hd,hf,he⟩ := failure_diffuse Z hw ad hc hm ha h
  obtain ⟨v,hv,hvk,hm',hp'⟩ := pieces k hk hp hd hf
  exact hp' (he v hv hvk hm')

#check failure_diffuse
#check completed_of_closed_pieces
#print axioms failure_diffuse
#print axioms completed_of_closed_pieces
end DMeasure
end IU.SmallTests
