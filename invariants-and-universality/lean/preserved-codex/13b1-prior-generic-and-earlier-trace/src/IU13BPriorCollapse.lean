import IU13BPriorChildren

namespace IU13B1.Prior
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

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


structure Access (M : Presentation Ω) (d p l b : V.obj) : Prop where
  system : ∃ T v X Y, V.mem M.carrier T ∧ V.isTrans T ∧ Keys V d T X Y ∧
    Enumerates M T d p v ∧ DeskSet M X Y v l b

theorem access [Countable V.obj] (M : Presentation Ω) (d : V.obj) (h : Ω.valid p) :
    ∃ q l b, Refines Ω q p ∧ Access M d q l b := by
  obtain ⟨T,t',m⟩ := ground_transitive_cover V M.carrier
  obtain ⟨q,v,e,r⟩ := refine_directory M t' d h
  obtain ⟨X,Y,k'⟩ := keys V d T
  obtain ⟨l,b,c⟩ := prepare_desk M X Y v
  exact ⟨q,l,b,e,⟨T,v,X,Y,m,t',k',r,c⟩⟩

def Captured (M : Presentation Ω) (g : Generic Ω G) (A f d : V.obj) :=
  let e := checkInclusion M g
  let E₀ := extension M g
  ∀ i, V.mem i A → V.mem i d → ∀ F I,
    Initial E₀ (filterObj M g) (e.j i) F → Thin E₀ (e.j A) (e.j f) F I →
    ∀ x u, V.mem x M.carrier → V.atPair x i u → V.mem u A → ∀ B : Stock E₀,
      Triple B (interpret E₀ F (e.j u)) →
      interpret E₀ I (e.j (V.app f u)) = interpret E₀ F (e.j u)

theorem Access.capture (a : Access M d p l b) (g : Generic Ω G)
    (d' : Collapse V H A U f (Causal.missed :: l₀)) (h : V.isTrans H)
    (ml : V.mem l A) (mb : V.mem b A) (hit : Reading.Hits V M.carrier M.edges A G)
    (pg : p ∈ G) : Captured M g A f d := by
  obtain ⟨T,v,X,Y,m,t',k',r,c⟩ := a.system
  let e := checkInclusion M g
  intro i ia ix F I ini b' x u x₀ slot y B ok
  have e₀ := c.children g d' h ml mb hit k' ix ia (r g pg) ini
  have fr := lifted_frame e d' t' b' e₀
  have j := (Certificate.entry_inside t' (t' _ m _ x₀) slot).2
  have next := fr.triple ok (e.j u) ((e.mem _ _).mpr j) ((e.mem _ _).mpr y) rfl
  rwa [StemCode.lift_app e d'.maps.1 y] at next

end IU13B1.Prior
