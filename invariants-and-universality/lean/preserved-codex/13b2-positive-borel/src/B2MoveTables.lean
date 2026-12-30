import B2MoveIssuer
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

def readTable (V : ZFCModel.{0}) (j K I E : V.obj) :=
  ∃ X Y, (∀ C, V.mem C X ↔ V.sub C K) ∧ (∀ Z, V.mem Z Y ↔ V.sub Z I) ∧
    V.Map E X Y ∧ ∀ C Z, V.mem C X → V.atPair E C Z → ∃ D, V.atPair j C D ∧
      ∀ z, V.mem z Z ↔ V.mem z I ∧ V.mem z D

theorem readTable.definable (V : ZFCModel.{0}) (j k i e : Nat) :
    V.D (fun s => readTable V (s j) (s k) (s i) (s e)) := by
  unfold readTable
  sets16410

theorem readTable.read (a : NominalIssuer V δ W H κ ℓ θ A R Y j)
    (h : readTable V j K I E) :
    V.Map E (V.power K) (V.power I) ∧
    ∀ C z, V.sub C K → (V.mem z (V.app E C) ↔ V.mem z I ∧ V.mem z (V.app j C)) := by
  obtain ⟨X,Y',x,y,m,r⟩ := h
  have ex : X = V.power K := V.laws.ext _ _ fun c => (x c).trans (V.laws.power_spec K c).symm
  have ey : Y' = V.power I := V.laws.ext _ _ fun c => (y c).trans (V.laws.power_spec I c).symm
  subst X Y'
  refine ⟨m,?_⟩
  intro C z ck
  have p := (x C).mpr ck
  obtain ⟨d,u,v⟩ := r _ _ p (m.2 _ p).2
  rw [map_at a.el.1 u]
  exact v z

theorem readTable.write (a : NominalIssuer V δ W H κ ℓ θ A R Y j)
    (l : V.mem E (V.app W δ))
    (m : V.Map E (V.power K) (V.power I))
    (r : ∀ C z, V.sub C K → (V.mem z (V.app E C) ↔ V.mem z I ∧ V.mem z (V.app j C))) :
    readTable V j K I E := by
  refine ⟨_,_,fun _ => V.laws.power_spec _ _,fun _ => V.laws.power_spec _ _,m,?_⟩
  intro C Z p q
  have t := a.v.trans a.h.1.1 (at_top _ _)
  have c := (sharp_ambient_ordered_mem_fields t (t _ l _ q)).1
  rw [← a.r.agree a.v a.θo (below_top a.δθ) (at_top _ _)] at c
  have g := a.r.mono a.θo (at_top _ _) a.δθ _ c
  obtain rfl := map_at m q
  exact ⟨_,(a.el.1.2 _ g).2,fun z => r _ z ((V.laws.power_spec _ _).mp p)⟩


end IU13B2.Dyadic.InternalTree.Loom
