import B2LegalMove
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

theorem actualAlphabet.uniform_moves (a : actualAlphabet V δ) (d : Woodin V δ)
    (t : V.sub H (V.app a.H δ)) :
    ∃ κ, V.mem κ δ ∧ V.Card κ ∧ V.mem V.omega κ ∧
    ∀ ℓ, V.mem κ ℓ → V.mem ℓ δ → ∀ θ, V.Ordinal θ → V.mem δ θ →
    ∃ R Y j, ∀ A, V.mem A (V.app a.H δ) → V.isTrans A → (∃ b, V.mem b A) →
      Nonempty (localMove V δ a.H H κ ℓ θ R Y j A) := by
  obtain ⟨h,F,v,e⟩ := d
  rw [a.levelsOk.agree v h.1.1 (at_top _ _) (at_top _ _)] at t
  obtain ⟨κ,k,c,w,s⟩ := e H t
  refine ⟨κ,k,c,w,?_⟩
  intro ℓ m l θ o f
  have z : V.mem (supportCutoff ℓ) δ := inaccessible_no_last_rank h _
    (inaccessible_no_last_rank h _ (inaccessible_no_last_rank h _ l))
  have r : V.mem κ (supportCutoff ℓ) := (V.mem_succ _ _).mpr (.inl
    ((V.mem_succ _ _).mpr (.inl ((V.mem_succ _ _).mpr (.inl m)))))
  obtain ⟨R,Y,j,vr,tr,el,_,_,b,u,y,g⟩ := s _ r z θ o f
  refine ⟨R,Y,j,?_⟩
  intro A p q x
  exact choose_local_move
    ⟨h,a.levelsOk,k,w,m,l,o,f,vr,tr,el,b,u,y,g,p,x⟩ q

theorem actualAlphabet.occurs (a : actualAlphabet V δ) (u : V.mem x (V.app a.H δ)) :
    let ι := checkInclusion (levyPresentation V δ) a.gen
    let E := extension (levyPresentation V δ) a.gen
    ∃ j n, V.mem j δ ∧ V.app a.ρ j = x ∧ E.mem n E.omega ∧ E.app a.F n = ι.j x := by
  intro ι E
  obtain ⟨j,k,v⟩ := a.onto x u
  obtain ⟨n,g,e⟩ := a.table.onto _ ((ι.mem _ _).mpr u)
  exact ⟨j,n,k,v,g,e⟩


end IU13B2.Dyadic.InternalTree.Loom
