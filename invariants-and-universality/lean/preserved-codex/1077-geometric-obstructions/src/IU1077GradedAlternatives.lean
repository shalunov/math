import IU1077WordObstruction
import IU1077Boundary
set_option autoImplicit false
open scoped Classical
namespace IU1077.Graded.Parameters
noncomputable section
open Presentation Graded Function Subgroup
variable (P : Parameters)

def sphere_failure : Prop :=
  ∃ u : Disk P.Label, u ≠ [] ∧ boundary P.relator u = 1 ∧ counts u ≠ 0 ∧
    ¬GradedPair P.relator P.rank u

def compression_failure : Prop :=
  ∃ (H : Subgroup P.GroupAtInfinity) (k : ℕ) (A : Word),
    A ∈ periods (P.q k) (k+1) ∧ H ≠ ⊤ ∧
    let a := value P.limitMap A
    a ≠ 1 ∧ a ∈ H ∧
    (∃ w : Word, value P.limitMap w ∈ H ∧ value P.limitMap w ∉ zpowers a) ∧
    (∀ w : Word, value P.limitMap w ∈ H → value P.limitMap w ∉ zpowers a →
      P.d*(k+1) < w.length) ∧
    (∃ i : Fin 2, let g := P.limitMap (FreeGroup.of i)
                  g*a*g⁻¹ ∉ H)

theorem collapsed_sphere {k : ℕ} {A : Word} (ha : A ∈ periods (P.q k) (k+1))
    (hc : value P.limitMap A = 1) : P.sphere_failure :=
  graded_obstruction P.relator P.rank (fun hr => P.survives hr ha hc)

/-- The three open geometric alternatives are retained explicitly.
In particular, neither the monster nor the multiplier is an input. -/
theorem graded_alternatives (hd : 3 ≤ P.d) (hg : 2 ≤ P.gaps) (hp : P.gaps < P.p.val) :
    P.sphere_failure ∨
      (Infinite P.GroupAtInfinity ∧ IsSimpleGroup P.GroupAtInfinity ∧
        (P.disk_failure ∨ P.compression_failure ∨
          (Monster P.GroupAtInfinity P.p ∧
            Nonempty (Cover.Multiplier P.GroupAtInfinity ≃* FreeCentre)))) := by
  by_cases hr : Injective (read P.relator)
  · right
    have h₂ : 2 ≤ P.d := by omega
    have hpos : 0 < P.gaps := by omega
    have hin := P.infinite_of_independent h₂ hpos hp hr
    refine ⟨hin,P.simple hd,?_⟩
    by_cases hf : Finite P.Label
    · exact Or.inl (P.finite_disk hf)
    right
    by_cases ht : ∀ H : Subgroup P.GroupAtInfinity, H ≠ ⊥ → H ≠ ⊤ → Nat.card H = P.p.val
    · right
      have := P.perfect h₂ hpos hp
      have : Countable P.Label := P.counted
      have : Infinite P.Label := ⟨hf⟩
      obtain ⟨d⟩ := nonempty_denumerable P.Label
      let e : Relations P.relator ≃* FreeCentre :=
        (MulEquiv.ofBijective (read P.relator) ⟨hr,read_onto P.relator⟩).symm.trans
          (AddEquiv.toMultiplicative (Finsupp.domCongr (Denumerable.eqv P.Label)))
      exact ⟨⟨hin,P.exponent,ht⟩,relation_to_multiplier P.limitMap (QuotientGroup.mk'_surjective _) e⟩
    left
    push Not at ht
    obtain ⟨H,hb,ht,hs⟩ := ht
    obtain ⟨u,k,A,ha,hn,hm,hw,hl⟩ := P.subgroup_gap H hb ht hs
    have hu := P.relocate_proper ht u
    exact ⟨_,k,A,ha,hu,hn,hm,hw,hl,P.one_step hd ha hn _ hm hu⟩
  exact Or.inl (graded_obstruction P.relator P.rank hr)

theorem missing_monster (h : ¬ MonsterExists)
    (hd : 3 ≤ P.d) (hg : 2 ≤ P.gaps) (hp : P.gaps < P.p.val) :
    P.sphere_failure ∨ P.disk_failure ∨ P.compression_failure := by
  rcases P.graded_alternatives hd hg hp with hs|⟨_,_,hdisk|hc|⟨hm,he⟩⟩
  · exact Or.inl hs
  · exact Or.inr (Or.inl hdisk)
  · exact Or.inr (Or.inr hc)
  exact False.elim (h ⟨_,_,_,hm,he⟩)

end
end IU1077.Graded.Parameters
