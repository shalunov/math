import IU13BCausalLaw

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

theorem row (p : Prior V δ a D K) (iD : V.mem i D)
    (b : Solves V δ a K c B) (h : V.mem i c)
    (u : Solves V δ a K d U) (k : V.mem i d) (e : Same V B U i) (v : V.obj) :
    V.atPair B i v ↔ V.atPair U i v := by
  by_cases l : V.atPair K i v
  · exact (b.2 _ h v l).trans ((p _ iD v l _ _ e).trans (u.2 _ k v l).symm)
  exact ⟨fun z => (l (b.1 _ z)).elim,fun z => (l (u.1 _ z)).elim⟩

theorem compare (p : Prior V δ a D K) (o : V.Ordinal D)
    (b : Solves V δ a K c B) (tc : V.isTrans c)
    (u : Solves V δ a K d U) (td : V.isTrans d)
    (iD : V.mem i D) (h : V.mem i c) (k : V.mem i d) (v : V.obj) :
    V.atPair B i v ↔ V.atPair U i v := by
  by_contra no
  obtain ⟨Z,q⟩ := V.cut D (push c (push d (push B (V.env U))))
    (fun s => V.mem (s 0) (s 1) ∧ V.mem (s 0) (s 2) ∧
      ¬∀ w, V.atPair (s 3) (s 0) w ↔ V.atPair (s 4) (s 0) w) (by int16410)
  change ∀ j, V.mem j Z ↔ V.mem j D ∧ V.mem j c ∧ V.mem j d ∧
    ¬∀ w, V.atPair B j w ↔ V.atPair U j w at q
  obtain ⟨j,hj,m⟩ := V.laws.foundation _ (nonempty_set ((q _).mpr ⟨iD,h,k,fun r => no (r v)⟩))
  obtain ⟨a₀,c₀,d₀,n⟩ := (q _).mp hj
  apply n
  apply row p a₀ b c₀ u d₀
  intro l e
  exact Classical.byContradiction fun z => m _ e ((q _).mpr
    ⟨o.1 _ a₀ _ e,tc _ c₀ _ e,td _ d₀ _ e,z⟩)

end IU13B1.Causal
