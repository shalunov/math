import ResponseNames1634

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
    {P : InternalForcing M} {Y K J ρ a b c : ZFSet.{u}}

def BijectionFormula (_ : ZFSet.{u}) (w : Nat → ZFSet.{u}) (f : ZFSet.{u}) :=
  Injects (w 0) (w 1) f ∧ ∀ y ∈ w 1, ∃ x ∈ w 0, pair x y ∈ f

def bijection_test {N : ZFSet.{u}} (U : Space N) {w : Nat → ZFSet.{u}} (m : Params N w) :
    Test (root N w) (BijectionFormula N w) := by
  unfold BijectionFormula
  uniform_def U m

def NamedSize (P : InternalForcing M) (J K ρ : ZFSet.{u}) :=
  GroundName P ρ ∧ UniformNameFor P (fun G F =>
    let Y := val P G ρ
    Pow (extension P G) J Y ∧ Injects Y K F ∧ ∀ y ∈ K, ∃ x ∈ Y, pair x y ∈ F)

include B W in
theorem named_size (v : Square M c) (u : AtMost M c P.carrier) (km : K ∈ M)
    (r : GroundName P ρ) (s : ∀ G, Generic P G → Pow (extension P G) J (val P G ρ))
    (p : ∀ G, Generic P G → PowerSize (extension P G) J K) : NamedSize P J K ρ := by
  refine ⟨r,?_⟩
  apply choose_test B W v u (r.head (basic_name B P km).only) BijectionFormula (@bijection_test)
  · intros; rfl
  · intro G g f _
    simp only [Arguments,push,BijectionFormula,val_checkName P G g.nonempty,s G g,true_and]
  intro G g
  obtain ⟨X,x,h,b⟩ := p G g
  have e : X = val P G ρ := by
    have q := s G g
    apply ZFSet.ext
    intro t
    rw [q.2]
    exact ⟨fun j => have m := (generic_space B.axioms g).down x j
                    ⟨m,fun _ z => (h t m).mp j _ z⟩,
      fun j => (h t j.1).mpr (fun _ z => j.2 z)⟩
  subst X
  obtain ⟨F,m,a⟩ := b
  exact ⟨F,m,s G g,a⟩

structure FixedArithmetic (P : InternalForcing M) (a b c ρ : ZFSet.{u}) : Prop where
  continuum : NamedSize P omega b ρ
  power : ∃ η, NamedSize P a c η
  ordinals : ∀ G, Generic P G → ThreePreserved P G a b c ∧ DisplayLow (extension P G) a b c

include B W in
theorem fixed_arithmetic (k : Square M c) (am : a ∈ M) (bm : b ∈ M)
    (u : AtMost M c P.carrier) (t : NamesReals P ρ)
    (p : ∀ G, Generic P G → DisplayLow (extension P G) a b c) : FixedArithmetic P a b c ρ := by
  have s := basic_name B P am
  obtain ⟨η,m,n,h⟩ := power_name B.axioms s.1 s.2
  refine ⟨named_size B W k u bm t.1 t.2 (fun G g => (p G g).2.2.2.1),
    ⟨η,named_size B W k u k.mem ⟨m,n⟩ ?_ (fun G g => (p G g).2.2.2.2)⟩,?_⟩
  · intro G g
    have a := h g
    rwa [val_checkName P G g.nonempty] at a
  intro G g
  have r := p G g
  exact ⟨three_preserved rfl r.1 r.2.1 r.2.2.1,r⟩

end IU1634.Internal
