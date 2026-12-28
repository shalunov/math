import IU13BCausalUnion

namespace IU13B1.Causal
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

open IU13B1.Supports
variable {i c m w : V.obj}
variable {δ : Rule}

theorem renew (h : Express δ) (V : ZFCModel.{0}) (a K B : V.obj) :
    ∃ X, V.sub X K ∧ ∀ i v, V.atPair X i v ↔ V.atPair K i v ∧ δ V a B i v := by
  have g (a B i v : Nat) : V.D (fun s => δ V (s a) (s B) (s i) (s v)) := localD (h a B i v) V
  obtain ⟨X,x⟩ := V.cut K (push a (V.env B))
    (fun s => ∃ i v, s 0 = V.ordered i v ∧ δ V (s 1) (s 2) i v) (by
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.both
      · int16410
      apply g)
  refine ⟨X,fun _ m => ((x _).mp m).1,?_⟩
  intro i v
  constructor
  · intro m
    obtain ⟨y,_,_,e,h⟩ := (x _).mp m
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    exact ⟨y,h⟩
  exact fun m => (x _).mpr ⟨m.1,i,v,rfl,m.2⟩

theorem advance (h : Express δ) (p : Prior V δ a D K) (o : V.Ordinal D)
    (m : V.mem i D) (b : Solves V δ a K i B) :
    ∃ X, Solves V δ a K (V.succ i) X ∧ Same V X B i := by
  obtain ⟨X,x,q⟩ := renew h V a K B
  have e : Same V X B i := by
    intro j u v
    exact (q j v).trans ⟨fun r => (b.2 _ u _ r.1).mpr r.2,
      fun r => ⟨b.1 _ r,(b.2 _ u _ (b.1 _ r)).mp r⟩⟩
  refine ⟨X,⟨x,?_⟩,e⟩
  intro j u v l
  refine (q _ _).trans ((and_iff_right l).trans ?_)
  rcases (V.mem_succ _ _).mp u with y|rfl
  · exact (p _ (o.1 _ m _ y) _ l _ _ (fun k z => e k (o.2.1 _ m _ y _ z))).symm
  exact (p _ m _ l _ _ e).symm

end IU13B1.Causal
