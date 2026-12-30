import B2TicketBuild
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

variable {C : V.obj} {𝓖 : SharpTruthFrame V U B}

theorem ticket_atom (syn : syntaxFor 𝓖 P) (p : ticketProgram V P e k) (iw : V.mem i V.omega)
    (l : V.Rel 𝓖.C V.omega R (sharpRootRead V x)) :
    V.atPair R (ticketNode V e k i) y ↔ sharpTagAt V e x i y := by
  have c := p.node syn iw
  have t (w : V.mem y V.omega) := (l.2 _ _ c w).trans (sharp_literal_root_read V e k i x y)
  exact ⟨fun h => (t (sharp_rel_bound_cross l h).2).mp h,
    fun h => (t (sharp_tag_index_range syn.1 p.data h).2.2).mpr h⟩

theorem ticket_child (syn : syntaxFor 𝓖 P) (p : ticketProgram V P e k) (iw : V.mem i V.omega)
    (l : V.Rel 𝓖.C 𝓖.C R (sharpChildRead V x)) :
    V.atPair R (ticketNode V e k i) y ↔ ∃ j, y = ticketNode V e k j ∧ sharpTagAt V e x i j := by
  have c := p.node syn iw
  have t (w : V.mem y 𝓖.C) := (l.2 _ _ c w).trans (sharp_literal_child_read V e k i x y)
  constructor
  · intro h
    exact (t (sharp_rel_bound_cross l h).2).mp h
  rintro ⟨j,rfl,h⟩
  exact (t (p.node syn (sharp_tag_index_range syn.1 p.data h).2.2)).mpr ⟨j,rfl,h⟩

def correspondingNodes (V : ZFCModel.{0}) (e k u K C x y : V.obj) :=
  ∃ j, V.mem j C ∧ x = ticketNode V e k j ∧ y = ticketNode V u K j

theorem correspondingNodes.graph (syn : syntaxFor 𝓖 P) (p : ticketProgram V P e k)
    (p' : ticketProgram V P u K) (h : rootedAt V e i C b) :
    ∃ R, ∀ x y, V.atPair R x y ↔ correspondingNodes V e k u K C x y := by
  obtain ⟨R,r⟩ := V.relate 𝓖.C 𝓖.C (push (V.ordered e k) (push (V.ordered u K) (V.env C)))
    (fun s => ∃ j, V.mem j (s 4) ∧ s 0 = V.ordered (s 2) j ∧ s 1 = V.ordered (s 3) j)
    (by sets16410)
  refine ⟨R,fun x y => ⟨fun d => (r.2 _ _ (sharp_rel_bound_cross r d).1
    (sharp_rel_bound_cross r d).2).mp d,?_⟩⟩
  rintro ⟨j,l,rfl,rfl⟩
  exact (r.2 _ _ (p.node syn (h.nat l)) (p'.node syn (h.nat l))).mpr ⟨j,l,rfl,rfl⟩


end IU13B2.Dyadic.InternalTree.Loom
