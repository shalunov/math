import IU822FairExistence

/-! Consequences of the actual countable additivity predicate.
    The forward implication uses the internal disjoint-difference sequence
    in continuous_below. The reverse uses the actual complement in a
    two-term disjoint sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
open FirstOrder FirstOrder.Language IU822Internal IU822Internal.DiagProb
open IU822Internal.Maximal
namespace IU891.CoinLimits
universe u
variable {X : Type u} [L.Structure X] {μ A B U v w z F D i j : X}

theorem split (h : X ⊨ zf) (hm : borelProbability μ)
    (ha : app μ A v) (hb : app μ B w)
    (hd : ∀ x, mem x A → ¬mem x B) (hu : ∀ x, mem x U ↔ mem x A ∨ mem x B)
    (hz : app μ U z) : sumCut v w z := by
  obtain ⟨T,q,_,e,ht,k⟩ := two_term h hm ha hb hd
  have eq := zf_extensionality h T U (fun x => (e x).trans (hu x).symm)
  subst T
  rwa [← measure_unique hm ht hz]

theorem mono (h : X ⊨ zf) (hm : borelProbability μ)
    (ha : app μ A v) (hb : app μ B w) (s : sub A B) (e : app v i j) : app w i j := by
  obtain ⟨C,hc,t⟩ := MeasureLimits.borel_diff h (borel_of_value hm hb) (borel_of_value hm ha)
  obtain ⟨y,hy,_⟩ := hm.value hc
  have d : ∀ x, mem x A → ¬ mem x C := fun x a c => ((t x).mp c).2 a
  have b : ∀ x, mem x B ↔ mem x A ∨ mem x C := by
    intro x
    rw [t]
    exact ⟨fun k => or_iff_not_imp_left.mpr (fun g => ⟨k,g⟩),fun k => k.elim (s x) And.left⟩
  exact sum_mono_left h (cut_of_value hm ha) (split h hm ha hy d b hb) i j e

theorem continuity (h : X ⊨ zf) (hm : borelProbability μ)
    (hf : sequenceIn F D) (hb : ∀ k B, nat k → app F k B → borel B)
    (hi : ∀ k l B C, nat k → succ k l → app F k B → app F l C → sub B C)
    (hu : unionOf F U) :
    (∃ v, app μ U v ∧ app v i j) ↔
      ∃ k B, nat k ∧ app F k B ∧ ∃ w, app μ B w ∧ app w i j := by
  constructor
  · rintro ⟨q,hq,p,hp,hpq⟩
    obtain ⟨k,Y,r,hk,e,a,m⟩ := hm.continuous_below h hf hb hi hu hq hpq
    exact ⟨k,Y,hk,e,r,a,p,hp,m⟩
  · rintro ⟨k,Y,hk,e,q,hq,t⟩
    obtain ⟨V,hV,u⟩ := zf_borel_union h hf hb
    have eq := zf_extensionality h V U (fun x => (u x).trans (hu x).symm)
    subst V
    obtain ⟨r,a,_⟩ := hm.value hV
    exact ⟨r,a,mono h hm hq a (fun x hx => (hu x).mpr ⟨k,Y,hk,e,hx⟩) t⟩

end IU891.CoinLimits
