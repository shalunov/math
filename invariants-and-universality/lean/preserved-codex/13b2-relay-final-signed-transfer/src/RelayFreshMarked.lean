import RelaySignedShort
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

theorem full_old_trace [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) G)
    {A' : (extension M g).obj}
    (tests : ContinuousTests (extension M g) A')
    (rel : ∀ x y, V.mem x (C V) → V.mem y (C V) →
      (V.atPair A x y ↔ (extension M g).atPair A' ((checkInclusion M g).j x) ((checkInclusion M g).j y))) :
    let e := checkInclusion M g
    ∃ r v H Z, OnOld V Q₀ R₀ G e r v H ∧ OldTrace e A v Z := by
  intro e
  let E := extension M g
  obtain ⟨W⟩ := stock_exists V
  obtain ⟨_,visible,_⟩ := segment_object M g R₀
  obtain ⟨z,_,tower,law⟩ := pushed_share s m W (s.after g) e visible
  obtain ⟨i,k,r,v,H,_,l⟩ := realize_factor z tower
  obtain ⟨Z,_,a,_,_,_,f⟩ := borel_trace l tests
  have edge (x y) (h : rootValue V Q₀ R₀ G x y) :
      E.atPair (i.j (Dyadic.F (factor_first z))) (e.j x) (e.j y) := by
    have q := (i.graph _ _ _).mpr ((law x y).mp h)
    rw [k,k] at q
    exact q
  have step (x y) (h : rootValue V Q₀ R₀ G x y) : E.app v (e.j x) = e.j y :=
    map_at l.2.1.1 (l.2.2.2 _ _ (edge x y h)).1
  refine ⟨r,v,H,Z,⟨l.1,l.2.1,l.2.2.1,zero_rule (factor_first z) i k l,?_⟩,a,?_⟩
  · intro x y b
    refine ⟨step x y,fun u => ?_⟩
    obtain ⟨t,_,h,_⟩ := root_total s m g b
    exact e.inj _ _ ((step x t h).symm.trans u) ▸ h
  intro x b
  obtain ⟨y,j,h,_⟩ := root_total s m g b
  exact ⟨y,j,(step x y h).symm,(f _ _ (old_real e b) (edge _ _ h)).trans (rel _ _ b j).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
