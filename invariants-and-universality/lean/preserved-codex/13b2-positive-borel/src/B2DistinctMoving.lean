import B2OverlapRequired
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

variable {Q'' J' L' Y' M' : a'.ext.obj}

variable {A' B' U' n' : a'.ext.obj}

theorem movingAction.sameCritical
    {u' : V.obj} (g : movingAction a' H θ C β (clockCell V b κ A x) z)
    (h : movingAction a' H θ C u' (clockCell V b' k' B y) z) : κ = k' := by
  obtain ⟨_,_,_,_,_,_,_,_,_,m,e,_,_,_,_,_,_,a⟩ := g
  obtain ⟨_,_,_,_,_,_,_,_,_,m',f,_,_,_,_,_,_,l⟩ := h
  have u := (clockCell.unique e).2.1
  have v := (clockCell.unique f).2.1
  exact (u.trans (movingLetter.critical (m := m) (m' := m') (a.symm.trans l))).trans v.symm

theorem variedSeries.eligible (r : variedSeries a' H θ C D X J d I' L' Q'' P' U')
    (h : a'.ext.mem n' a'.ext.omega) (e : a'.ext.app U' n' = a'.emb.j u)
    (y : V.mem z (V.app a'.H δ)) (p : a'.ext.atPair (a'.emb.j J) (a'.ext.app P' n') (a'.emb.j z)) :
    ∃ β, movingAction a' H θ C β u z := by
  obtain ⟨β,b,v⟩ := (a'.emb.members _ _).mp (r.requests.2 _ h).1
  have a := (r.track.2 _ h).1
  rw [e,a'.emb.mem] at a
  rw [r.pair _ h,← v,e,← a'.emb.ordered,a'.emb.graph] at p
  exact ⟨β,(r.policy.legal _ _ _ b a y).mp p⟩

theorem variedSeries.disjoint (r : variedSeries a' H θ C D X J d I' L' Q'' P' U')
    (h : a'.ext.mem n' a'.ext.omega) (l : a'.ext.mem A' a'.ext.omega)
    (p : a'.ext.atPair (a'.emb.j J) (a'.ext.app P' n') (a'.ext.app a'.F A')) :
    ¬a'.ext.atPair (a'.emb.j J) (a'.ext.app P' (a'.ext.succ n')) (a'.ext.app a'.F A') := by
  intro q
  obtain ⟨z,b,v⟩ := (a'.emb.members _ _).mp (a'.table.1.2 _ l).1
  rw [← v] at p q
  obtain ⟨_,_,κ,_,_,k',_,_,_,_,_,_,_,t,_,_,_,_,_,e,_,_,_,u,_⟩ := r.read h
  obtain ⟨_,a⟩ := r.eligible h t b p
  obtain ⟨_,y⟩ := r.eligible (a'.ext.laws.infinity.1.2 _ h) u b q
  have i := a.sameCritical y
  rw [i] at e
  exact no_self_at _ e


end IU13B2.Dyadic.InternalTree.Loom
