import RelayObservedRoot
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem concrete_coupled [Countable V.obj] (sys : System V P L T D₀ φ ψ) (hc : CH V)
    (s : Cross.Stage V P L T D₀ Q R a) (b : Generic (internalOrder sys.iter.orderOn) G)
    {X : (s.world b).obj}
    (w : Residual V P a (segment V G Q) (checkInclusion s.site (s.before b)) X)
    (v : Generic (internalOrder (w.orderOn sys.iter.orderOn)) (imageFilter (checkInclusion s.site (s.before b)) G))
    {P' L' S K : (s.world b).obj} {φ' ψ' : Formula} (sys' : System (s.world b) P' L' S K φ' ψ') :
    let E := s.world b
    let e := checkInclusion s.site (s.before b)
    let M := Cross.graph (w.orderOn sys.iter.orderOn)
    let M' := Cross.graph sys'.iter.orderOn
    ∃ I, ∃ y : Generic (internalOrder sys'.iter.orderOn) I,
      (∃ f F, E.atPair f E.empty (e.j a) ∧
        Traced (checkInclusion M v) P' f E.omegaTwo (filterObj M v) F I) ∧
      ∃ j : Inclusion (extension M v) (extension M' y), Function.Surjective j.j ∧
        ∀ x, j.j ((checkInclusion M v).j x) = (checkInclusion M' y).j x := by
  intro E e M M'
  obtain ⟨f,d₀⟩ := offset_map s.here
  have t := omega_two sys hc (.inl s.here) s.left s.site (s.before b)
  have d := d₀.absolute e t
  obtain ⟨k,t₀⟩ := d.reverse
  have r := concrete_iteration sys d₀ s.left s.site (s.before b) t w sys' t₀ hc
  have h := ways_change (mountedSite _) M (mountedSite _) M' r
  let I := recoverAt M' M (e.j f) E.omegaTwo v
  obtain ⟨y,_,l,n⟩ := RoundTrip.roles (M := M') (M' := M) (i := E.omegaTwo)
    (j := E.omegaTwo) (f := e.j f) (g := k) h.2 v (G := I) rfl
  obtain ⟨j,surj,co,_⟩ := views_iso M v M' y n l
  have c : M'.carrier = P' := graph_carrier _
  have bounds (p) (m : E.mem p M'.carrier) := ((cut_full_order sys'.iter p).mp (c ▸ m)).2
  obtain ⟨F,law⟩ := traced_exists M' M v E.laws.omegaTwo_spec.1.1 bounds (e.j f)
  rw [c] at law
  refine ⟨I,y,⟨e.j f,F,?_,law⟩,j,surj,co⟩
  rw [←d.first]
  exact (d.map.2 _ (E.laws.omegaTwo_spec.1.1.1 _ E.laws.omegaTwo_spec.2.1 _
    (E.laws.omegaOne_spec.1.1.1 _ E.laws.omegaOne_spec.2.1 _ E.laws.infinity.1.1))).2

end IU13B2.Dyadic.InternalTree.Loom
