import B2IssuedSeries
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

variable {a' : actualAlphabet V δ}

variable {P' I' : a'.ext.obj}

open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {O' C' S' : V.obj}

variable {G' Q' U' n' i' u'' v'' : a'.ext.obj}

variable {T' : a'.ext.obj}

theorem issuedSeries.read (w : issuedSeries a' H κ θ d R A x P' I' G' Q' T')
    (u : a'.ext.mem n' a'.ext.omega) (c : readyStage V δ a'.H H κ B y)
    (r : a'.ext.app T' n' = clockCell a'.ext n' i' (a'.emb.j B) (a'.emb.j y)) :
    ∃ i, a'.ext.mem i a'.ext.omega ∧ a'.ext.mem i' i ∧
      ∃ ℓ R' Y j, ∃ m : localMove V δ a'.H H κ ℓ θ R' Y j B,
        a'.ext.mem (a'.ext.app Q' n') (a'.emb.j ℓ) ∧
        a'.ext.app a'.F (a'.ext.app I' i) = a'.emb.j m.issue.record ∧
        a'.ext.app T' (a'.ext.succ n') =
          clockCell a'.ext (a'.ext.succ n') i (a'.emb.j m.T) (a'.emb.j (V.app m.f y)) ∧
        copiedTest m y := by
  obtain ⟨D,U,h,k,g'⟩ := w.coding
  have v := g'.next _ u
  rw [r] at v
  obtain ⟨i,l,b,t,r',Y',j',m,z,e,a,p⟩ := w.tables.readNext w.run w.system w.mark h k c
    (g'.path.2 _ (a'.ext.laws.infinity.1.2 _ u)).1 v
  exact ⟨i,l,b,t,r',Y',j',m,z,(w.tables.read _ l).symm.trans e,a,p⟩

theorem issuedSeries.cofinal (w : issuedSeries a' H κ θ d R A x P' I' G' Q' T')
    (k : V.mem β δ) :
    ∃ n i h B y, a'.ext.mem n a'.ext.omega ∧ a'.ext.mem i a'.ext.omega ∧
      a'.ext.mem h i ∧ readyStage V δ a'.H H κ B y ∧
      a'.ext.app T' n = clockCell a'.ext n h (a'.emb.j B) (a'.emb.j y) ∧
      ∃ ℓ R' Y j, ∃ m : localMove V δ a'.H H κ ℓ θ R' Y j B,
        V.mem β ℓ ∧ V.mem β (V.app m.f κ) ∧
        a'.ext.app a'.F (a'.ext.app I' i) = a'.emb.j m.issue.record ∧
        a'.ext.app T' (a'.ext.succ n) =
          clockCell a'.ext (a'.ext.succ n) i (a'.emb.j m.T) (a'.emb.j (V.app m.f y)) ∧
        copiedTest m y := by
  obtain ⟨n,z,e⟩ := a'.heightAt w.system.bound w.system.height k
  obtain ⟨h,B,y,_,c,r⟩ := w.row z
  obtain ⟨i,v,p,ℓ,S₁,Y',j',m,l,b,t,f⟩ := w.read z c r
  rw [w.tables.target _ z,e] at l
  have u := (a'.emb.mem _ _).mp l
  exact ⟨n,i,h,B,y,z,v,p,c,r,ℓ,S₁,Y',j',m,u,f.bound _ u,b,t,f⟩

theorem actualAlphabet.cofinal_series (a : actualAlphabet V δ) (w : Woodin V δ) :
    ∃ d, ∀ H, V.sub H (V.app a.H δ) → ∃ κ, V.Card κ ∧
      ∀ θ, V.Ordinal θ → V.mem δ θ → ∃ R A x P I G Q T,
        issuedSeries a H κ θ d R A x P I G Q T := by
  obtain ⟨d,p⟩ := a.bank w
  refine ⟨d,?_⟩
  intro H h
  obtain ⟨κ,v,t⟩ := p H h
  refine ⟨κ,v,?_⟩
  intro θ o l
  obtain ⟨R,P,I,s,r,_⟩ := t θ o l
  obtain ⟨A,x,G,Q,T,a⟩ := r.series s h
  exact ⟨R,A,x,P,I,G,Q,T,a⟩


end IU13B2.Dyadic.InternalTree.Loom
