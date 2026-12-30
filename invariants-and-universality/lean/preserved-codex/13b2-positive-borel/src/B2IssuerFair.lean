import B2IssuerRun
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

theorem issuerRun.fair (t : issuerRun a' d R P' I') (s : moveSystem a' H κ θ d R)
    {n : a'.ext.obj} (w : a'.ext.mem n a'.ext.omega)
    (k : V.mem β δ) (r : V.mem A (V.app a'.H δ)) (q : V.isTrans A) (ne : ∃ y, V.mem y A) :
    ∃ i, a'.ext.mem i a'.ext.omega ∧ a'.ext.mem n i ∧
      ∃ ℓ R' Y j, ∃ m : localMove V δ a'.H H κ ℓ θ R' Y j A,
        V.mem β ℓ ∧ a'.ext.app a'.F (a'.ext.app I' i) = a'.emb.j m.issue.record ∧
          a'.ext.app P' (a'.ext.succ i) = a'.emb.j ℓ := by
  let pat (x : a'.ext.obj) := ∃ z, x = a'.emb.j z ∧ issuesAt V δ a'.H H κ θ A z
  obtain ⟨z,u,v⟩ := a'.heightAt s.bound s.height k
  unfold issuerRun at t
  have hits := t.dominates a'.table.1 w u pat
  have e : ∃ i, a'.ext.mem i a'.ext.omega ∧ a'.ext.mem n i ∧
      pat (a'.ext.app a'.F (a'.ext.app I' i)) ∧
      a'.ext.mem (a'.ext.app (a'.emb.j d) (a'.ext.app a'.F z))
        (a'.ext.app P' (a'.ext.succ i)) := by
    apply hits
    · intro b bw
      obtain ⟨i,iw,ib,l,S',Y',j',m,f,g',a⟩ := s.rich A r q ne b bw
      refine ⟨i,iw,ib,⟨_,f,_,_,_,_,m,rfl⟩,?_⟩
      intro x h
      rw [g']
      exact a x h
    rintro i x iv xu ⟨y,p,a⟩ b
    exact (s.rule.lift s.height a'.emb iv xu).mpr ⟨b,A,y,p,a⟩
  obtain ⟨i,iw,ib,⟨_,f,l,S',Y',j',m,rfl⟩,a⟩ := e
  have val : a'.ext.app P' (a'.ext.succ i) = a'.emb.j l := by
    rw [t.step _ iw,f]
    exact (lift_app a'.emb s.height.1 (x := m.issue.record) m.table).trans
      (congrArg a'.emb.j (s.height.local m))
  rw [v,val] at a
  exact ⟨i,iw,ib,l,S',Y',j',m,(a'.emb.mem _ _).mp a,f,val⟩


end IU13B2.Dyadic.InternalTree.Loom
