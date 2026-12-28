import UniformSelection1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {P : InternalForcing M} {K : ZFSet.{u}} {w : Nat → ZFSet.{u}}
  (B : Ground M l) (W : TransitiveZFC M)

def GroundName (P : InternalForcing M) (τ : ZFSet.{u}) := τ ∈ M ∧ HereditaryName P τ

theorem GroundName.mem {τ} (t : GroundName P τ) (G : Set P.Conditions) :
    val P G τ ∈ extension P G := (mem_extension P G _).mpr ⟨_,t.1,t.2,rfl⟩

def UniformNameFor (P : InternalForcing M) (ϕ : Set P.Conditions → ZFSet.{u} → Prop) :=
  ∃ τ, GroundName P τ ∧ ∀ G, Generic P G → ϕ G (val P G τ)

include B W in
theorem choose_test (v : Square M K) (u : AtMost M K P.carrier) (hw : Names P w)
    (p : ZFSet.{u} → (Nat → ZFSet.{u}) → ZFSet.{u} → Prop)
    (f : ∀ {N : ZFSet.{u}}, Space N → ∀ {v}, Params N v → Test (root N v) (p N v))
    (code : ∀ (N : ZFSet.{u}) (U : Space N) v (h : Params N v),
      (f B.space (show Params M w from fun i => (hw i).1)).code = (f U h).code)
    {ϕ : Set P.Conditions → ZFSet.{u} → Prop}
    (spec : ∀ G, Generic P G → ∀ x ∈ extension P G, p (extension P G) (Arguments P G w) x ↔ ϕ G x)
    (total : ∀ G, Generic P G → ∃ x ∈ extension P G, ϕ G x) : UniformNameFor P ϕ := by
  have m : Params M w := fun i => (hw i).1
  obtain ⟨τ,tm,hn,k⟩ := uniform_selection B W v u hw (f B.space m).code
  have t : GroundName P τ := ⟨tm,hn⟩
  refine ⟨_,t,?_⟩
  intro G g
  have s := generic_space B.axioms g
  have l := arguments_mem (G := G) hw
  have e (x) (b : x ∈ extension P G) :
      Holds (extension P G) (push x (Arguments P G w)) (f B.space m).code ↔ ϕ G x := by
    rw [code _ s _ l]
    exact ((f s l).sound _ b).trans (spec G g x b)
  obtain ⟨x,b,d⟩ := total G g
  exact (e _ (t.mem G)).mp (k G g ⟨_,b,(e x b).mpr d⟩)

include B in
theorem basic_name (P : InternalForcing M) {x} (m : x ∈ M) :
    GroundName P (checkName P x) :=
  ⟨checkName_mem P (B.axioms.basic.checkFragment P) m,hereditary_checkName P x⟩

theorem GroundName.head {x} (a : GroundName P x) (h : Names P w) : Names P (push x w) :=
  h.more a.1 a.2

theorem GroundName.only {x} (a : GroundName P x) : Names P (fun _ => x) :=
  fun _ => a

end IU1634.Internal
