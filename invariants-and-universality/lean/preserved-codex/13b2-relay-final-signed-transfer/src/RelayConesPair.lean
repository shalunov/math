import RelayConesPins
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

open IU11121.Hull

theorem StrongSection.reject (s : StrongSection V U H π (l.map coreCut))
    (m : ∀ φ ∈ decisionRequests, φ ∈ l) : RejectCut V H := by
  have h := s.inner.transitive
  have w := s.accept ciTrim (m _ (by simp [decisionRequests]))
  have c : trims V H := fun _ t u v => w _ u (V.env t) (fun _ => v)
  have d := s.accept ciDecision (m _ (by simp [decisionRequests]))
  intro P X Q B p x q b
  obtain ⟨T,r,u⟩ := d _ p _
    (in_push _ (in_push _ (in_push _ (in_push (V.env P) (fun _ => p) b) q) x) s.inner.omega)
  refine ⟨T,r,fun a => (u _).trans (and_congr_right fun i => ?_)⟩
  exact or_congr (reject_exact h c (h _ p _ i) q) (not_congr
    (exists_congr fun _ => and_congr_right fun j => reject_exact h c (h _ p _ j.1) q))

theorem StrongSection.pairs (s : StrongSection V U H π (l.map coreCut))
    (j : ∀ φ ∈ liftRequests, φ ∈ l) : pairLifts V H := by
  have req (θ) (i : θ ∈ nameRequests) := j θ
    (List.mem_append_right _ (List.mem_append_left _ i))
  have a := s.packet (fun _ i => j _ (List.mem_append_left _ (List.mem_append_right _ i)))
  have u := s.names a.1 req
  have rest := fun {θ} m => j θ (List.mem_append_right _ (List.mem_append_right _ m))
  obtain ⟨c,d⟩ := s.count (rest (List.mem_append_left _ (by simp [countRequests])))
  obtain ⟨y,z,t⟩ := s.pins (fun _ i => rest (List.mem_append_right _ (List.mem_append_left _ i)))
  have b : CandidateOps V H := ⟨⟨u,c,y,d,z⟩,
    s.reject (fun _ i => rest (List.mem_append_right _ (List.mem_append_right _ i)))⟩
  refine ⟨b,t,a,fun W => ?_⟩
  obtain ⟨_,_,r,g,_⟩ := s.first
  obtain ⟨_,_,_,k,i,_,_,w,m,_⟩ := s.stages.2 W
  exact ⟨_,_,_,_,r,w,m,k,i,g,fun _ _ p x e => lift_pair b t r w m k i s.size p x e⟩

end IU13B2.Dyadic.InternalTree.Loom
