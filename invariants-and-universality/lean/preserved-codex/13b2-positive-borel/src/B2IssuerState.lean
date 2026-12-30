import B2IssuerClub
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

def movingState (a : actualAlphabet V δ) (H C D : V.obj) :=
  ∀ u, V.mem u D ↔ ∃ b κ A x, u = clockCell V b κ A x ∧ V.mem b δ ∧ V.mem κ C ∧
    readyStage V δ a.H H κ A x

theorem issuerFamily.bound_state (p : issuerFamily a' H θ C)
    (l : V.mem b δ) (k : V.mem κ C) (z : readyStage V δ a'.H H κ A x) :
    V.mem (clockCell V b κ A x) (V.app a'.H δ) := by
  have r := p.bound
  have v := a'.levelsOk
  have tr := v.trans r.1.1 (at_top _ _)
  have add {x y} := @rank_limit_closed_ordered V δ a'.H x y v r.1.1 (inaccessible_no_last_rank r)
  have ord := v.ordinals r.1.1 (at_top _ _)
  exact add (ord _ l) (add (ord _ ((p.supplies _).mp k).1) (add z.small (tr _ z.small _ z.test)))

theorem issuerFamily.states (p : issuerFamily a' H θ C) : ∃ D, movingState a' H C D := by
  let B := V.app a'.H δ
  obtain ⟨D,s⟩ := V.cut B (push δ (push C (push B (V.env H))))
    (fun s => ∃ b k z y, s 0 = V.ordered b z ∧ z = V.ordered k y ∧ V.mem b (s 1) ∧
      V.mem k (s 2) ∧ stageTest V (s 3) (s 4) k y)
    (by unfold stageTest Sets.isTrans; sets16410)
  change ∀ u, V.mem u D ↔ V.mem u B ∧ ∃ b k z y, u = V.ordered b z ∧
    z = V.ordered k y ∧ V.mem b δ ∧ V.mem k C ∧ stageTest V B H k y at s
  refine ⟨D,fun u => (s u).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,b,k,_,_,rfl,rfl,l,m,A,x,rfl,g',t,h,v,y,q⟩
    exact ⟨b,k,A,x,rfl,l,m,g',t,h,v,y,q⟩
  rintro ⟨b,k,A,x,rfl,l,m,v⟩
  exact ⟨p.bound_state l m v,b,k,_,_,rfl,rfl,l,m,A,x,rfl,v.small,v.trans,v.critical,v.test,
    v.bits,v.comparisons⟩

theorem movingState.start (p : issuerFamily a' H θ C) (q : movingState a' H C D) :
    ∃ κ A x, V.mem κ C ∧ V.Card κ ∧ comparedBase V δ a'.H H κ A x ∧
      V.mem (clockCell V V.omega κ A x) D := by
  obtain ⟨κ,_,l,k⟩ := p.unbounded _ p.bound.2.1
  obtain ⟨A,x,v⟩ := comparedBase.exists a'.levelsOk p.bound ((p.supplies _).mp l).1 H
  exact ⟨κ,A,x,l,k,v,(q _).mpr ⟨_,_,_,_,rfl,p.bound.2.1,l,v.ready⟩⟩


end IU13B2.Dyadic.InternalTree.Loom
