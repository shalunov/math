import DeltaPreservation1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {N Y D H f g : ZFSet.{u}} (U : Space N)

def SquareResponse (Y D H f g : ZFSet.{u}) :=
  IsFunc Y Y f ∧ IsFunc Y Y g ∧
    ∀ x ∈ Y, ∀ y ∈ Y, ∀ u v, pair x u ∈ f → pair y v ∈ g →
      ∀ z, pair (pair x y) z ∈ H ↔ pair (pair u v) z ∈ D

def BoundedResponse (Y D H f g : ZFSet.{u}) :=
  IsFunc Y Y f ∧ IsFunc Y Y g ∧
    ∀ x ∈ Y, ∀ y ∈ Y, ∀ u ∈ Y, ∀ v ∈ Y, pair x u ∈ f → pair y v ∈ g →
      ∀ z ∈ Y, pair (pair x y) z ∈ H ↔ pair (pair u v) z ∈ D

theorem response_iff (d : IsFunc (prod Y Y) Y D) (h : IsFunc (prod Y Y) Y H) :
    BoundedResponse Y D H f g ↔ SquareResponse Y D H f g := by
  constructor
  · rintro ⟨l,r,a⟩
    refine ⟨l,r,?_⟩
    intro x i y j u v p q z
    have k := a _ i _ j _ (pair_mem_prod.mp (l.1 p)).2 _ (pair_mem_prod.mp (r.1 q)).2 p q
    exact ⟨fun m => (k z (pair_mem_prod.mp (h.1 m)).2).mp m,
      fun m => (k z (pair_mem_prod.mp (d.1 m)).2).mpr m⟩
  rintro ⟨l,r,a⟩
  exact ⟨l,r,fun x i y j u _ v _ p q z _ => a x i y j u v p q z⟩

def responseFormula (_ : ZFSet.{u}) (w : Nat → ZFSet.{u}) (g : ZFSet.{u}) :=
  BoundedResponse (w 1) (w 2) (w 3) (w 0) g

set_option maxHeartbeats 4000000 in
def response_test {w : Nat → ZFSet.{u}} (h : Params N w) :
    Test (root N w) (responseFormula N w) := by
  unfold responseFormula BoundedResponse
  uniform_def U h

theorem response_code {M' : ZFSet.{u}} (V : Space M') {w v : Nat → ZFSet.{u}}
    (h : Params N w) (k : Params M' v) :
    (response_test U h).code = (response_test V k).code := rfl

variable (B : Ground M l) (W : TransitiveZFC M) {P : InternalForcing M}
    {K ρ τ : ZFSet.{u}}

def NamedResponses (P : InternalForcing M) (ρ τ : ZFSet.{u}) :=
  ∀ σ, GroundName P σ → ∃ α β, GroundName P α ∧ GroundName P β ∧
    ∀ G, Generic P G → let Y := val P G ρ
    IsFunc (prod Y Y) Y (val P G σ) →
      SquareResponse Y (val P G τ) (val P G σ) (val P G α) (val P G β)

include B W in
theorem NameOfHost.responses (v : Square M K) (u : AtMost M K P.carrier)
    (h : NameOfHost P ρ τ) : NamedResponses P ρ τ := by
  intro σ guest
  let w := push ρ (push τ (fun _ => σ))
  have hw : Names P w := h.1.1.head (h.2.1.head guest.only)
  have m : Params M w := fun i => (hw i).1
  let a := (response_test B.space (m.cons guest.1)).code
  obtain ⟨α,am,an,left⟩ := uniform_selection B W v u hw (.ex a)
  have la : GroundName P α := ⟨am,an⟩
  obtain ⟨β,bm,bn,right⟩ := uniform_selection B W v u (la.head hw) a
  have rb : GroundName P β := ⟨bm,bn⟩
  refine ⟨α,β,la,rb,?_⟩
  intro G t
  dsimp only
  intro f
  have j := h.2.2 G t
  have spec (x) (i : x ∈ extension P G) (y) (k : y ∈ extension P G) :
      Holds (extension P G) (push y (push x (Arguments P G w))) a ↔
        SquareResponse (val P G ρ) (val P G τ) (val P G σ) x y := by
    have l := (arguments_mem (G := G) hw).cons i
    have n := generic_space B.axioms t
    unfold a
    rw [response_code B.space n _ l]
    exact ((response_test n l).sound y k).trans (response_iff j.2.1 f)
  obtain ⟨x,i,y,k,p⟩ := j.2.2 _ (guest.mem G) f
  have z := left G t ⟨x,i,by rw [Holds]; exact ⟨y,k,(spec _ i _ k).mpr p⟩⟩
  rw [Holds] at z
  have eq : Arguments P G (push α w) = push (val P G α) (Arguments P G w) := by
    funext i; cases i <;> rfl
  have r := right G t
  rw [eq] at r
  exact (spec _ (la.mem G) _ (rb.mem G)).mp (r z)

end IU1634.Internal
