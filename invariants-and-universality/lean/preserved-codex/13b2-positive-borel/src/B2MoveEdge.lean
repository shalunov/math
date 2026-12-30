import B2MoveCarrier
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

open RankSets
variable {π₀ Q₀ Y₀' T₀ : N₀.obj}

variable {V₀ E₁ E₂ o c' : V.obj}

def readEdge (V : ZFCModel.{0}) (o κ ℓ A j I K Z V₀ E₁ E₂ G W₀ q T f : V.obj) :=
  readStock V o κ ℓ I K Z V₀ ∧ readTable V j K I E₁ ∧ readTable V j Z V₀ E₂ ∧
    readCarrier V K A G E₁ I W₀ ∧ readQuotient V K A I E₂ W₀ q T f

theorem readEdge.definable (V : ZFCModel.{0}) (o k l a j i b z v d e g w q t f : Nat) :
    V.D (fun s => readEdge V (s o) (s k) (s l) (s a) (s j) (s i) (s b) (s z) (s v) (s d)
      (s e) (s g) (s w) (s q) (s t) (s f)) := by
  unfold readEdge
  repeat first | apply readStock.definable | apply readTable.definable |
    apply readCarrier.definable | apply readQuotient.definable | apply ZFCModel.D.both

theorem readEdge.read (a : NominalIssuer V δ W H κ ℓ θ A R Y j)
    (p : readEdge V V.omega κ ℓ A j I K Z V₀ E₁ E₂ G W₀ q T f) :
    NominalShortEdge V κ ℓ A j I K Z V₀ E₁ E₂ G W₀ q T f := by
  obtain ⟨⟨l,t,s,v⟩,d,e,⟨g,r⟩,m,n,u,b⟩ := p
  obtain ⟨h,i⟩ := d.read a
  obtain ⟨h',i'⟩ := e.read a
  refine ⟨l,t,s,v,h,i,h',i',g,r,m,?_,?_,?_⟩
  · intro y z
    obtain ⟨w,c,o'⟩ := n _ z
    exact ⟨w,c,map_at m o'⟩
  · intro w z x y
    exact u _ _ _ _ x y (m.2 _ x).2 (m.2 _ y).2
  intro x y r'
  obtain ⟨i,j,_,c,d',rfl,o'⟩ := b _ _ r'
  exact ⟨i,j,c,d',o'⟩

theorem localMove.writeEdge (a : localMove V δ W H κ ℓ θ R Y j A) :
    readEdge V V.omega κ ℓ A j a.I a.K a.Z a.V₀ a.E₁ a.E₂ a.G a.W₀ a.q a.T a.f := by
  have tr := a.issuer.v.trans a.issuer.h.1.1 (at_top _ _)
  have split {x y} := @sharp_ambient_ordered_mem_fields V _ x y tr
  have tail₂ := (split (split a.table).2).2
  have tail₅ := (split (split (split tail₂).2).2).2
  have last := split (split (split tail₅).2).2
  have p := a.edge
  refine ⟨⟨p.labels,p.tuples,p.sourcePairs,p.targetPairs⟩,
    readTable.write a.issuer last.1 p.table p.read₁,readTable.write a.issuer last.2 p.table₂ p.read₂,
    ⟨p.partials,p.reps⟩,p.map,?_,?_,?_⟩
  · intro y z
    obtain ⟨w,c,rfl⟩ := p.onto _ z
    exact ⟨w,c,(p.map.2 _ c).2⟩
  · intro w z x y u v b c
    rw [← map_at p.map b,← map_at p.map c]
    exact p.membership _ _ u v
  intro x y b
  obtain ⟨s,g,c,d,e⟩ := p.diagonal _ _ b
  exact ⟨s,g,_,c,d,rfl,e⟩


end IU13B2.Dyadic.InternalTree.Loom
