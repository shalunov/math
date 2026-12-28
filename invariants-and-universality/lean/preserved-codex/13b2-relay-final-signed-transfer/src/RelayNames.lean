import RelayTickets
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

theorem ciLocal : codesIn (fun V H r =>
    ∃ Z, V.mem Z H ∧ V.sub Z (r 1) ∧ Paired V (r 2) Z ∧ V.mem (r 0) Z) :=
  ciSome (ciAnd (ciSub 0 2) (ciAnd (ciPaired 3 0) (ciMem 1 0)))

noncomputable def nameRequests : List Formula :=
  [codeOf (P := fun V H _ _ => cutAbove V H) ciAbove,request ciLocal,
    request (ciTicket 1 2 0 3 4),request (ciPoss 1 2 0 3 4),request (ciInv 1 2 0 3 4),
    request (ciCell (ciVote 3 4 0 1 5))]

theorem PrefixView.above [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (j : codeOf (P := fun V H _ _ => cutAbove V H) ciAbove ∈ l) :
    cutAbove E (readDomain e D G₀) := by
  obtain ⟨r,m,_⟩ := v.parameters
  let p : codesIn (fun V H _ => cutAbove V H) := ciAbove
  have y := v.realized.2.2.2.2.2
  apply (Classical.choose_spec p E _ v.realized.1 (localValue e G₀ f ∘ r)
    (fun a => (y _).mpr ⟨_,m a,rfl⟩)).mp
  apply v.transfer j m
  intro Z i I g
  let a := s₁.before g
  let N := s₁.site
  have h := ambient_algebra N a v.large v.carrier i
  have d := (ambient_semantics N a i).domain
  exact (Classical.choose_spec p _ _ h.trans (a.name ∘ r)
    (fun n => (d _).mpr ⟨_,v.w.c.hull.inside _ (m n),rfl⟩)).mpr
      (ambient_above N a v.large v.carrier i)

theorem PrefixView.name_ops [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (sp : splitData V A) (b : ∀ φ ∈ fragmentList, φ ∈ l)
    (j : ∀ φ ∈ searchRequests, φ ∈ l) (m : ∀ φ ∈ nameRequests, φ ∈ l) :
    FragmentOps E (readDomain e D G₀) := by
  have h := v.fragment sp b
  refine ⟨v.paths sp b j,v.above (m _ (by simp [nameRequests])),?_,?_,?_⟩
  · intro P D p d
    exact v.accept ciLocal (m _ (by simp [nameRequests])) _ d (push D (E.env P))
      (in_push _ (fun _ => p) d)
  · intro P T x y p t i l
    let r := push P (push T (push x (E.env y)))
    have s : ∀ n, E.mem (r n) (readDomain e D G₀) :=
      in_push _ (in_push _ (in_push _ (fun _ => l) i) t) p
    exact ⟨v.accept (ciTicket 1 2 0 3 4) (m _ (by simp [nameRequests])) _ p r s,
      v.accept (ciPoss 1 2 0 3 4) (m _ (by simp [nameRequests])) _ p r s,
      v.accept (ciInv 1 2 0 3 4) (m _ (by simp [nameRequests])) _ p r s⟩
  intro P Q T N p q t n
  have z := v.accept (ciCell (ciVote 3 4 0 1 5)) (m _ (by simp [nameRequests]))
  exact cell_cut (J := fun V _ r => Vote V (r 3) (r 4) (r 0) (r 1) (r 5))
    h q p z (push P (push T (E.env N))) (in_push _ (in_push _ (fun _ => n) t) p)

end IU13B2.Dyadic.InternalTree.Loom
