import RelayInternalGround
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

noncomputable def sampleName (V : ZFCModel.{0}) (B f x : V.obj) :=
  interpret V B (V.app f x)

structure SampleExtension (M : Presentation O) (l forms : List Formula) (X A U f B Y : V.obj)
    (G : Set V.obj) : Prop where
  hull : InnerHull V (ownDense :: l) X A U f
  elect : Elector M A G
  visible : Visible (diagonal V) B (ownFilter V A f G)
  order : OrderOn V (V.app f M.carrier) (V.app f M.edges)
  generic : LocalFilter V (V.app f M.carrier) (V.app f M.edges) U (ownFilter V A f G)
  domain : readings V A V (sampleName V B f) Y
  transitive : V.isTrans Y
  old : V.sub U Y
  omega : V.mem V.omega Y
  small : Count V Y
  truth : ∀ φ ∈ forms, ∀ r : Nat → V.obj, (∀ i, V.mem (r i) A) →
    (atVote M G r φ ↔ Sat V Y (sampleName V B f ∘ r) φ)

theorem sample_extension (M : Presentation O) (l forms : List Formula)
    (v : O.valid p) (m : Count V S) (params : List V.obj) :
    ∃ X A U f B Y G, SampleExtension M l forms X A U f B Y G ∧
      p ∈ G ∧ V.sub S A ∧ ∀ x ∈ params, V.mem x A := by
  have a := ((needsNames V).both (needDense V)).both ((want_ground V).both (needList V forms))
  obtain ⟨X,A,U,f,h,⟨⟨cuts,d⟩,checks,needed⟩,s,t⟩ :=
    a.take (ownDense :: l) m (p :: M.carrier :: M.edges :: params)
  have pc := t p (by simp)
  have pp := t M.carrier (by simp)
  have pl := t M.edges (by simp)
  obtain ⟨G,g,b,B,i⟩ := make_local_filter (graph_order M) h.c d pl pc ((M.valid _).mpr v)
  have n : NameSlice M X A U f [] G := ⟨h.transitive,h.c,cuts _ _ _ pp pl,g⟩
  have w : Elector M A G := ⟨g,pp,pl⟩
  obtain ⟨Z,z⟩ := V.cartesian U U
  obtain ⟨tr,old,ω,sm,_⟩ := n.domain_data i (checks X) pp z
  have model := n.model i z
  refine ⟨X,A,U,f,B,interpret V B Z,G,⟨h,w,i,own_order h.c pp pl (graph_order M),
    ?_,model.domain,tr,old,ω,sm,?_⟩,b,s,fun x u => t x (by simp [u])⟩
  · apply (own_local (h.dense (by simp)) h.transitive (by simp) pp pl).mpr
    rw [trace_filter g]
    exact g
  intro φ u r k
  exact w.truth k model (needed _ u)

end IU13B2.Dyadic.InternalTree.Loom
