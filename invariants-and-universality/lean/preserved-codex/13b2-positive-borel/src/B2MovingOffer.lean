import B2MovingArrow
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

theorem issuerFamily.choose (p : issuerFamily a' H θ C) (m : movingState a' H C D)
    (l : V.mem β δ) (y : V.mem u D) :
    ∃ z, V.mem z (V.app a'.H δ) ∧ movingAction a' H θ C β u z := by
  obtain ⟨b,κ,A,x,rfl,o,k,v⟩ := (m _).mp y
  obtain ⟨kd,w,r⟩ := (p.supplies κ).mp k
  obtain ⟨k',g',q,s,t⟩ := p.nextCard kd l o
  have i := ((p.supplies _).mp g').1
  have d' := inaccessible_no_last_rank p.bound _ i
  have n := below_top t
  obtain ⟨R',Y',j',e⟩ := r _ d' n
  have a := issuerCode.read p.bound a'.levelsOk kd w n d' p.ord p.above
    v.small ⟨_,v.critical⟩ e
  obtain ⟨f⟩ := choose_local_move a v.trans
  have b' := v.step p.mark f
  have u := p.bound_state d' g' (b'.raise v.critical (at_top _ _))
  have add {x y} := @rank_limit_closed_ordered V δ a'.H x y a'.levelsOk p.bound.1.1
    (inaccessible_no_last_rank p.bound)
  exact ⟨_,add (a'.levelsOk.ordinals p.bound.1.1 (at_top _ _) _ d') (add u f.table),
    b,κ,A,x,k',_,_,_,_,f,rfl,g',q,s,t,at_top _ _,b',rfl⟩



end IU13B2.Dyadic.InternalTree.Loom
