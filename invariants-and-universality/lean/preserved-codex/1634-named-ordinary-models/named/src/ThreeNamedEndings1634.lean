import UniformPowers1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) (W : TransitiveZFC M)
    {a b c t O H τ r : ZFSet.{u}} (v : Levels M l a b c t)
    {P : Plain M a b c} {C : Comparison P O H} {A : Continuation C τ r}

def ExcludeBorel (R : InternalForcing M) (ρ : ZFSet.{u}) :=
  ∀ σ, GroundName R σ → ∀ G, Generic R G →
    let Y := val R G ρ
    let D := val R G σ
    UniversalSquare (extension R G) Y D →
      ¬ BorelDecoder (extension R G) Y D ∧ ¬ BorelSquare (extension R G) Y D

def ExcludeAbstract (R : InternalForcing M) :=
  ∀ σ, GroundName R σ → ∀ G, Generic R G → ¬ RealSquare (extension R G) (val R G σ)

/-- All names precede the generic quantifiers. The power names for the
reals are also the domains and codomains of the decoder names. -/
structure NamedEndings (A : Continuation C τ r) : Prop extends PrintedEndings A where
  positiveNames : ∃ ρ σ, FixedArithmetic A.full a b c ρ ∧
    NameOfSigma A.full ρ σ ∧ NamedResponses A.full ρ σ
  cohenNames : ∃ ρ σ, FixedArithmetic C.full a b c ρ ∧
    NameOfHost C.full ρ σ ∧ NamedResponses C.full ρ σ ∧ ExcludeBorel C.full ρ
  plainNames : (∃ ρ, FixedArithmetic P.full a b c ρ) ∧ NameDiagonal P ∧ ExcludeAbstract P.full

include B W v in
theorem named_endings (h : PrintedEndings A) : NamedEndings A := by
  have k := (v.steps B).2.2.square B
  have x := continuation_size B v C A
  have y := comparison_size B v C
  have z := plain_size B v P
  obtain ⟨ρ,σ,p⟩ := sigma_host_name B W v h
  obtain ⟨ρ',σ',q⟩ := cohen_host_name B W v h
  obtain ⟨ρ'',m⟩ := reals_name B P.full
  refine ⟨h,⟨ρ,σ,fixed_arithmetic B W k v.first.1 v.second.1 x p.1.1
    (fun G g => (h.sigmaModel G g).1),p,p.1.responses B W k x⟩,
    ⟨ρ',σ',fixed_arithmetic B W k v.first.1 v.second.1 y q.1
      (fun G g => (h.cohenModel G g).1.1),q,q.responses B W k y,?_⟩,
    ⟨⟨ρ'',fixed_arithmetic B W k v.first.1 v.second.1 z m (fun K g => (h.plain K g).1)⟩,
      plain_name_diagonal B W v h,?_⟩⟩
  · intro ν _ G g
    dsimp only
    intro d
    have c := h.cohenModel G g
    have p := q.1.2 G g
    exact ⟨fun e => c.2 ⟨_,_,p,d,e⟩,fun e => c.1.2.2 ⟨_,_,p,d,e⟩⟩
  intro ν _ G g d
  exact (h.plain G g).2.2 ⟨_,d⟩

include B v in
/-- The two ordinary finite Cohen continuations use the very same second
factor. Each has its own internal meaning of uncountable. -/
theorem comparison_deltas {G I K} (h : ComparisonModels B A G I K) :
    AddDelta (extension C.graph (restrictFilter C.graph G)) (prod b omega) P.add ∧
      AddDelta (extension P.locked (P.last.right K)) (prod b omega) P.add := by
  have m := B.space.prod v.second.1 B.nat
  have d := add_delta B h.middle.toTransitiveZFC h.middle.includeGround P.reals m
  have e := add_delta B h.locked.toTransitiveZFC h.locked.includeGround P.reals m
  exact ⟨d,e⟩

end IU1634.Internal
