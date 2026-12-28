import IU13BPriorTransfer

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


open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {h : V.obj} {env : Env V}
variable {α : Property}

variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)
variable (nxt : Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
variable {yes : Bool} {p' h' x' y' : V.obj}

variable {P' L' T'₁ D' Q' R' S' C' q' : V.obj}
variable (sys : System V P' L' T'₁ D' φ ψ)

include w₀ in
theorem jury [Countable V.obj]
    (hk : V.mem k V.omegaOne) (cut : Cut V P' k J)
    (copy : Translation M (Cross.graph (cut_order sys.iter.orderOn cut)) d A U f b π v W j K β μ R S D T σ)
    (hp : V.mem p' J) (ml : V.Map l V.omega B)
    (ph : Pairing V h) (hx : real V x)
    (rj : Rejects (Cross.graph (cut_order sys.iter.orderOn cut)) h x p' σ yes) :
    let N := Cross.graph (cut_order sys.iter.orderOn cut)
    ∃ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁ I u,
      Next N A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁ ∧
      Rise.Ready V P' L' A₁ ∧ V.mem S A₁ ∧ V.mem T A₁ ∧ V.mem p' A₁ ∧
      Contrary N h x p' T yes U₁ f₁ ∧
      Refines (internalOrder (cut_order sys.iter.orderOn cut)) u p' ∧
      Reading.Master V N.carrier N.edges A₁ u ∧
      ∀ {G}, ∀ g : Generic (internalOrder (cut_order sys.iter.orderOn cut)) G,
        u ∈ G → CandidateAt N A₁ U₁ f₁ p' l I g ∧
          Inner V A S f₁ (Collected V A₁ f₁ G) = Rows N g M.carrier A W β := by
  intro N
  have h' := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ hk
  obtain ⟨ls,args,apply'⟩ := veto N hx ph copy.realName.word rj
  obtain ⟨c₁,c₂,ag⟩ := agenda V P' L'
  let params := A :: U :: W :: p' :: c₁ :: c₂ :: l :: S :: D :: T :: args
  obtain ⟨_,_,H₁,A₁,U₁,f₁,b₁,π₁,s₁,r',v₁,X₁,Y₁,Z₁,u,data,a₁,ready,_,serve⟩ :=
    cut_reader sys h' cut N k σ (below_one hk) (Supports.forms ls) params
  have el := data.collapse.hull.elements
  have m₁ := w₀.main.collapse
  have nx : Next N A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r' v₁ X₁ Y₁ Z₁ (Supports.forms ls) :=
    ⟨⟨_,_,u⟩,data,⟨a₁ _ (by simp [params]),a₁ _ (by simp [params]),a₁ _ (by simp [params]),
        a₁ _ (by simp [params])⟩,
      ⟨el _ (a₁ _ (by simp [params])) m₁.hull.count,el _ (a₁ _ (by simp [params])) m₁.count,
        el _ (a₁ _ (by simp [params])) w₀.spine.small,el _ (a₁ _ (by simp [params])) copy.realName.size⟩,
      fun p hp => serve p ((N.valid _).mp hp)⟩
  have pa := a₁ p' (by simp [params])
  have sa := a₁ S (by simp [params])
  have ta := a₁ T (by simp [params])
  obtain ⟨I,make⟩ := candidate sys h' cut u.transitive data ag
    (a₁ _ (by simp [params])) (a₁ _ (by simp [params])) ml (a₁ _ (by simp [params])) pa
  obtain ⟨z,sv⟩ := serve p' hp pa
  have bad := apply' data.collapse u.transitive (fun r m => by simp [Supports.forms,m])
    (fun x m => a₁ x (by simp [params,m])) data.old data.edges pa ta
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,I,z,nx,ready,sa,ta,pa,bad,sv.2.1,sv.1,?_⟩
  intro G g hz
  have hit := master_hits N sv.1 g hz
  exact ⟨make g hit (g.weaker _ hz _ sv.2.1),(Causal.through w₀ copy nx sa ta g hit).1⟩

end IU13B1.Prior
