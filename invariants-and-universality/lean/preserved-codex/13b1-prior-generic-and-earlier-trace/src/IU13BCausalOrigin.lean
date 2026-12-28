import IU13BCausalPrepared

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
variable {o : V.obj}
variable {β : V.obj}
variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)
variable {Ω₁ : IU11121.Forcing.Order V.toSets} {M₁ : Presentation Ω₁}
variable {h : V.obj}
variable (nxt : Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
variable {U₀ ρ₀ f₀ f' u' g' z' C' B' τ' t' U' : V.obj} {A₀ : Stock V}
variable {Rel : Set V.obj → Set V.obj → Prop}
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}

open IU13B1.BranchLift
variable (sys : System V P L T D φ ψ)
    (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (stock : Stock (s₀.world g))
variable {Y₀ A₂ h₂ p₂ : (s₀.world g).obj}
  (k₀ : Cut V P d J) (dd : V.mem d V.omegaTwo) (ai : V.mem a d)
  (car : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (mt : Mounted s₀ X Y U H)
variable {P₂ L₂ T₂ D₂ f₂ : (s₀.world g).obj} {φ' ψ' : Formula}

include sys stock mt ai dd in
theorem origin [Countable V.obj] (hp : (s₀.world g).mem p₂ Y₀)
    (sys₂ : System (s₀.world g) P₂ L₂ T₂ D₂ φ' ψ')
    (gr : GraphName (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) car))
      ((checkInclusion s₀.site (s₀.before g)).j a) (filterObj s₀.site (s₀.before g))
      ((checkInclusion s₀.site (s₀.before g)).j R) f₂)
    (pair : Pairing (s₀.world g) h₂) (bl : Blocks sys₂ A₂ h₂)
    (τ₂ : (s₀.world g).obj) (ls : List Formula) :
    let M := s₀.world g
    let e := checkInclusion s₀.site (s₀.before g)
    let B := Cross.graph (tail_order e (cut_order s₀.it.orderOn k₀) car)
    ∃ Q' R', Cut M P₂ M.empty Q' ∧ Cut M P₂ (M.succ M.empty) R' ∧
      Prepared B sys₂ (e.j a) (e.j d) p₂ τ₂ h₂ A₂ f₂ Q' R' ls := by
  intro M e B
  have := extension_countable s₀.site (s₀.before g)
  obtain ⟨C₂,u⟩ := quotient_set e R Q a (filter_mem s₀.site (s₀.before g))
    (fun _ i => (s₀.before g).valid _ i)
  obtain ⟨N⟩ := triple_presentation stock
  obtain ⟨ρ₂,lk⟩ := link_exists s₀ g stock u N
  obtain ⟨op,live⟩ := opened sys s₀ g stock k₀ dd ai car u mt lk hp
  have r : Overlap.Recorded B stock C₂ ρ₂ f₂ := fun z y eq _ _ hx hy =>
    Overlap.graph_at s₀ g stock k₀ car u mt lk z y eq gr hx hy
  apply prepare sys₂ B stock ((e.mem _ _).mpr ai)
    (ordinal_up e (ord_mem V.laws.omegaTwo_spec.1.1 dd)) op live r pair bl τ₂ ls
  intro H' A' hl x m v
  exact Hulls.entries sys.iter k₀ car hl x ((B.valid _).mp m) v

end IU13B1.Causal
