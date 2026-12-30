import B2TrackedPacket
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

variable {a' : actualAlphabet V δ} {G' D' T' U' γ' : N₀.obj}

def blockedGame (V : ZFCModel.{0}) (δ R : V.obj) :=
  noTable V R ∧ originalSign V R ∧
  (∀ {O : IU11121.Forcing.Order V.toSets} (M : Presentation O),
    (∃ ξ P Q, projectionWitness M R ξ P Q) ∨ trackedFailure M R) ∧
  ((∃ ξ P Q, projectionWitness (levyPresentation V δ) R ξ P Q ∧
     ∀ a : actualAlphabet V δ, sideBlocked a.emb ξ P Q) ∨
    trackedFailure (levyPresentation V δ) R)

theorem originalSign.blocked [Countable V.obj] (u : originalSign V R)
    (h : allLiteralTails V) (δ : V.obj) (n : ¬won V R) : blockedGame V δ R := by
  have t : signedPayoff V R := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,r,s,_,_,m⟩ := u
    rcases m with rfl|rfl
    · exact r
    exact s
  refine ⟨t.no_table n,u,fun {_} M => u.tracked h M,?_⟩
  rcases u.tracked h (levyPresentation V δ) with ⟨ξ,P,Q,w⟩|g
  · exact .inl ⟨ξ,P,Q,w,w.forced_side n⟩
  exact .inr g

def blockedPair (M : Presentation O) (g : Generic O S) (δ : (extension M g).obj) :=
  let E := extension M g
  ∃ X π f k R N,
    (∀ r, E.mem r X → ∃ x y, E.mem x (C E) ∧ E.mem y (C E) ∧ r = E.ordered x y) ∧
    vertical E X ∧ closedTests E X ∧ ¬planeBorel E X ∧ mountedSigns E X ∧ Grid E π ∧
    finalPair M g X π f k R N ∧
    originalSign E R ∧ originalSign E N ∧
    (won E R ∨ blockedGame E δ R) ∧ (won E N ∨ blockedGame E δ N) ∧
    (blockedGame E δ R ∨ blockedGame E δ N)

theorem originalSign.pair [Countable V.obj] (t : allLiteralTails V) (δ : V.obj)
    (grid : Grid V π) (v : vertical V X) (u : closedTests V X)
    (x : mountedSigns V X) (j : jointPlayers V ℐ Q H π X f k R N)
    (n : ¬(won V R ∧ won V N)) :
    originalSign V R ∧ originalSign V N ∧
    (won V R ∨ blockedGame V δ R) ∧ (won V N ∨ blockedGame V δ N) ∧
    (blockedGame V δ R ∨ blockedGame V δ N) := by
  obtain ⟨r,l⟩ := j.signedPayoffs grid x
  have a : originalSign V R :=
    ⟨ℐ,Q,H,π,X,f,k,R,N,grid,v,u,x,j,r,l,r.onRegisters,l.onRegisters,.inl rfl⟩
  have b : originalSign V N :=
    ⟨ℐ,Q,H,π,X,f,k,R,N,grid,v,u,x,j,r,l,r.onRegisters,l.onRegisters,.inr rfl⟩
  have c {A} (z : originalSign V A) : won V A ∨ blockedGame V δ A :=
    or_iff_not_imp_left.mpr (z.blocked t δ)
  refine ⟨a,b,c a,c b,?_⟩
  exact or_iff_not_imp_left.mpr fun y => b.blocked t δ fun w =>
    n ⟨(c a).resolve_right y,w⟩

end IU13B2.Dyadic.InternalTree.Loom
