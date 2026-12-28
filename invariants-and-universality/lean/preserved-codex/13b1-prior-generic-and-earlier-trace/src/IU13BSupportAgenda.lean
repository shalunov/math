import IU13BSupportImage

namespace IU13B1.Supports
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}


def Agenda (V : ZFCModel.{0}) (P L z b : V.obj) :=
  (∃ R, V.Map z (V.power P) R ∧ ∀ X, V.sub X P → Resolver V X L (V.app z X)) ∧
    (∃ S, V.Map b (V.power P) S ∧ ∀ X, V.sub X P → V.app b X = V.power X)

theorem agenda (V : ZFCModel.{0}) (P L : V.obj) : ∃ z b, Agenda V P L z b := by
  obtain ⟨R,r⟩ := V.cartesian (V.power P) (V.power P)
  have pow (X) (x : V.mem X (V.power P)) : V.sub (V.power X) (V.power P) :=
    fun y m => (V.laws.power_spec _ _).mpr fun _ a =>
      (V.laws.power_spec _ _).mp x _ ((V.laws.power_spec _ _).mp m _ a)
  obtain ⟨S,s⟩ := V.relate (V.power P) (V.power R) (V.env L)
    (fun z => ∃ B, (∀ x, V.mem x B ↔ ∀ y, V.mem y x → V.mem y (z 0)) ∧
      FunctionOn V (z 1) B B ∧ ∀ x d, V.mem x B → V.atPair (z 1) x d →
        Reading.Decider V (z 0) (z 2) x d)
    (by unfold FunctionOn Reading.Decider; int16410)
  change V.Rel _ _ S (fun X u => ∃ B, (∀ x, V.mem x B ↔ V.sub x X) ∧ FunctionOn V u B B ∧
    ∀ x d, V.mem x B → V.atPair u x d → Reading.Decider V X L x d) at s
  obtain ⟨z,m,e⟩ := select s (by
    intro X x
    obtain ⟨z,t,y⟩ := resolve V X L
    refine ⟨z,(V.laws.power_spec _ _).mpr ?_,_,V.laws.power_spec X,function_on.mpr t,?_⟩
    · intro j i
      obtain ⟨u,h,rfl⟩ := t.1 _ i
      exact (r _).mpr ⟨_,_,pow _ x _ h,pow _ x _ (t.2 _ h).1,rfl⟩
    intro u d k h
    exact map_at t h ▸ y _ k)
  obtain ⟨W,w⟩ := V.relate (V.power P) (V.power (V.power P)) (V.env L)
    (fun z => ∀ x, V.mem x (z 1) ↔ ∀ y, V.mem y x → V.mem y (z 0)) (by int16410)
  change V.Rel _ _ W (fun X u => ∀ x, V.mem x u ↔ V.sub x X) at w
  obtain ⟨b,n,a⟩ := select w (fun X h =>
    ⟨_,(V.laws.power_spec _ _).mpr (pow X h),V.laws.power_spec X⟩)
  refine ⟨z,b,⟨_,m,?_⟩,_,n,?_⟩
  · intro X x
    obtain ⟨B,b',t,b₁⟩ := e _ ((V.laws.power_spec _ _).mpr x)
    obtain rfl := V.laws.ext B (V.power X) (fun i => (b' i).trans (V.laws.power_spec _ _).symm)
    have ty := function_on.mp t
    exact ⟨ty,fun i hi => b₁ _ _ hi (ty.2 _ hi).2⟩
  intro X x
  exact V.laws.ext _ _ fun i => (a _ ((V.laws.power_spec _ _).mpr x) i).trans
    (V.laws.power_spec _ _).symm

end IU13B1.Supports
