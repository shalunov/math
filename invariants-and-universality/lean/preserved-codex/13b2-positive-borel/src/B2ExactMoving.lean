import B2MovingAction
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

variable {C D' s' r' b' z' h' l' k' : V.obj}

theorem nextIssuerRecord.exact (p : issuerFamily a' H θ C) (q : movingState a' H C D)
    (v : V.mem u D) (g' : V.mem z (V.app a'.H δ)) :
    nextIssuerRecord V V.omega δ H θ C β u z ↔ movingAction a' H θ C β u z := by
  have ready := (q _).mp v
  have spec {b κ A x e} (r : u = clockCell V b κ A x) (e' : V.mem e (V.app a'.H δ)) :
      readyStage V δ a'.H H κ A x ∧
        (moveCode V V.omega δ H κ θ A e ↔ issuesAt V δ a'.H H κ θ A e) := by
    obtain ⟨_,_,_,_,r',_,k,c⟩ := ready
    obtain ⟨rfl,rfl,rfl,rfl⟩ := clockCell.unique (r.symm.trans r')
    obtain ⟨m,l,_⟩ := (p.supplies _).mp k
    exact ⟨c,moveCode.exact p.bound a'.levelsOk p.mark m l p.ord p.above
      c.small c.trans ⟨_,c.critical⟩ e'⟩
  constructor
  · rintro ⟨b,k,A,x,k',l,T,f,I,K,E₁,E₂,y,e,t,j,r,g,h,m,o,s,e₀,a,d',r₀,rfl,rfl⟩
    have tr := a'.levelsOk.trans p.bound.1.1 (at_top _ _)
    have em := (sharp_ambient_ordered_mem_fields tr (sharp_ambient_ordered_mem_fields tr g').2).2
    have a'₀ := clockAt.eq.mp r
    obtain ⟨c,v'⟩ := spec a'₀ em
    obtain ⟨ℓ,R',Y',j',f',z⟩ := v'.mp a
    have e₀' := (recordAt.eq.mp e₀).symm.trans z
    obtain ⟨rfl,_,rfl,rfl⟩ := edgeRecord.extract e₀'
    obtain rfl := map_at f'.step.1 d'
    obtain rfl := clockAt.eq.mp r₀
    exact ⟨_,_,_,_,_,_,_,_,_,f',a'₀,g,h,m,o,s,c.step p.mark f',by rw [z]; rfl⟩
  rintro ⟨b,k,A,x,k',l,R',Y',j',m,r,g,h,w,o,s,_,rfl⟩
  have z : V.mem m.issue.record (V.app a'.H δ) := m.table
  obtain ⟨c,e⟩ := spec r z
  exact ⟨b,k,A,x,k',l,m.T,m.f,m.I,m.K,m.E₁,m.E₂,_,m.issue.record,_,_,
    clockAt.eq.mpr r,g,h,w,o,s,recordAt.eq.mpr rfl,e.mpr ⟨_,_,_,_,m,rfl⟩,
    (m.step.1.2 _ c.test).2,clockAt.eq.mpr rfl,rfl,rfl⟩


end IU13B2.Dyadic.InternalTree.Loom
