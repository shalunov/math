import B2ReadMoving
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

theorem variedSeries.atHeight (r : variedSeries a' H θ C D X J d I' L' Q'' P' U')
    (h : a'.ext.mem n' a'.ext.omega) :
    ∃ ℓ, V.mem ℓ δ ∧ a'.ext.app (a'.emb.j d) (a'.ext.app L' (a'.ext.app P' n')) = a'.emb.j ℓ ∧
      ∃ t, a'.ext.app U' (a'.ext.succ n') = a'.emb.j (V.ordered ℓ t) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,m,_,_,_,_,_,_,_,_,_,_,_,_,u,_,e⟩ := r.read h
  exact ⟨_,m.issuer.ellδ,e,_,u⟩

theorem variedSeries.grows (r : variedSeries a' H θ C D X J d I' L' Q'' P' U')
    (h : a'.ext.mem n' a'.ext.omega) :
    a'.ext.mem (a'.ext.app (a'.emb.j d) (a'.ext.app L' (a'.ext.app P' n')))
      (a'.ext.app (a'.emb.j d) (a'.ext.app L' (a'.ext.app P' (a'.ext.succ n')))) := by
  obtain ⟨l,_,e,_,u⟩ := r.atHeight h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,m,_,_,v,_,_,_,b,_,_,k,_,_,_,_,y⟩ :=
    r.read (a'.ext.laws.infinity.1.2 _ h)
  have z := (ordered_inj (M := V) (a'.emb.inj _ _ (u.symm.trans v))).1
  rw [e,y,a'.emb.mem,z]
  exact (ord_mem m.issuer.h.1.1 m.issuer.ellδ).1 _ k _ b

theorem variedSeries.least (r : variedSeries a' H θ C D X J d I' L' Q'' P' U') :
    ∃ N, choiceRun a'.ext (a'.emb.j J) a'.F P' N (a'.emb.j d) ∧
      ∀ n, a'.ext.mem n a'.ext.omega →
        a'.ext.app a'.F (a'.ext.app N n) = a'.ext.app L' (a'.ext.app P' n) := by
  obtain ⟨N,m,s⟩ := sequence_of_choices r.positions r.pick.indices
  have e n (w : a'.ext.mem n a'.ext.omega) :
      a'.ext.app a'.F (a'.ext.app N n) = a'.ext.app L' (a'.ext.app P' n) := by
    rw [s _ w,(r.pick.least _ (r.positions.2 _ w).1).2.1]
  refine ⟨N,choiceRun.from_steps m a'.table.1 (lift_map a'.emb r.height.1) ?_ ?_ ?_,e⟩
  · intro n w
    rw [s _ w]
    exact (r.pick.least _ (r.positions.2 _ w).1).1
  · intro n w
    obtain ⟨l,v,t,_⟩ := r.atHeight w
    rw [e _ w,t]
    exact Rise.trans_image a'.emb (ord_mem r.policy.family.bound.1.1 v).1
  intro n w
  rw [e _ w,e _ (a'.ext.laws.infinity.1.2 _ w)]
  exact r.grows w


end IU13B2.Dyadic.InternalTree.Loom
