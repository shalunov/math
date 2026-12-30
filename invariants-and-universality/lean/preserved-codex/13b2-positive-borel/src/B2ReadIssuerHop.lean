import B2IssuerProtocol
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

theorem runTables.readNext (b : runTables a' d I' G' Q') (t : issuerRun a' d R P' I')
    (s : moveSystem a' H κ θ d R) (h : V.sub H (V.app a'.H δ))
    (r : stageStock V δ a'.H H κ D) (q : clockSet a'.ext (a'.emb.j D) U')
    (c : readyStage V δ a'.H H κ A x) (v : a'.ext.mem v'' U')
    (p : nextTest a'.ext G' Q' (clockCell a'.ext n' i' (a'.emb.j A) (a'.emb.j x)) v'') :
    ∃ i, a'.ext.mem i a'.ext.omega ∧ a'.ext.mem i' i ∧
      ∃ ℓ R' Y j, ∃ m : localMove V δ a'.H H κ ℓ θ R' Y j A,
        a'.ext.mem (a'.ext.app Q' n') (a'.emb.j ℓ) ∧
        a'.ext.app G' i = a'.emb.j m.issue.record ∧
        v'' = clockCell a'.ext (a'.ext.succ n') i (a'.emb.j m.T) (a'.emb.j (V.app m.f x)) ∧
        copiedTest m x := by
  obtain ⟨n,i,X,x₀,m,z,Z,y,e,β,l,k,g',a₀,b₀,c₀,d₀,u₁,u₂,u₃,u₄,u₅,u₆,u₇,u₈,u₉⟩ := p
  obtain ⟨rfl,rfl,rfl,rfl⟩ := clockCell.unique (clockAt.eq.mp u₁)
  obtain ⟨_,_,_,_,_,zw,_,v'⟩ := (q.decode a'.emb r _).mp v
  have zz := (clockCell.unique (v'.symm.trans (clockAt.eq.mp u₂))).2.1
  rw [zz] at zw
  obtain ⟨A₀,ℓ,R',Y',j',move,e',_⟩ := t.actual s zw
  have ep := (b.read _ zw).trans e'
  have eq := ((issuedRecord.lift a'.emb move).symm.trans ep.symm).trans
    ((map_at b.chosen u₆).trans (recordAt.eq.mp u₇))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := edgeRecord.extract eq
  have ax := a'.emb.inj _ _ h₂
  subst A₀
  subst l Z g'
  have right := map_at (lift_map a'.emb move.step.1) u₉
  rw [lift_app a'.emb move.step.1 c.test] at right
  subst y
  exact ⟨z,zw,u₄,ℓ,R',Y',j',move,by rwa [map_at b.request u₅],ep,
    by rw [clockAt.eq.mp u₂,u₃],c.step h move⟩


end IU13B2.Dyadic.InternalTree.Loom
