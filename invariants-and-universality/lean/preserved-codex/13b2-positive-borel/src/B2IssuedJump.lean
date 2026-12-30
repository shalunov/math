import B2IssuedFixed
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

theorem localMove.jumps (m : localMove V δ W H κ ℓ θ R Y j A) (h : V.mem κ A) :
    (∀ x, V.mem x κ → V.app m.f x = x) ∧ V.sub ℓ (V.app m.f κ) ∧
    V.mem κ (V.app m.f κ) ∧
    ∀ x, V.mem x A → ∀ i, V.mem i ℓ → (V.mem i (V.app m.f x) ↔ V.mem i (V.app j x)) := by
  have w := m.issuer
  have sub := m.before _ h
  obtain ⟨b,e,z,k⟩ := m.long_factor sub
  have l := (ord_mem w.h.1.1 w.ellδ).1
  have eq (x) (q : V.mem x A) (i) (r : V.mem i ℓ) :
      V.mem i (V.app m.f x) ↔ V.mem i (V.app j x) := by
    have v := (e.mem_iff (z _ r).1 (m.step.1.2 _ q).1).symm
    rwa [(z _ r).2,k _ q] at v
  have kx := issuer_below w _ (w.v.ordinals w.h.1.1 (at_top _ _) _ w.kδ)
  have jo := w.el.map_ordinal w.ty kx (ord_mem w.h.1.1 w.kδ)
  have p : V.mem ℓ (supportCutoff ℓ) := below_top (below_top (at_top _ _))
  have bound : V.sub ℓ (V.app m.f κ) :=
    fun i q => (eq _ h i q).mpr (jo.1 _ (jo.1 _ w.jump _ p) _ q)
  refine ⟨?_,bound,bound _ w.kell,eq⟩
  intro x r
  have v := z x (l _ w.kell _ r)
  exact e.2.1 _ _ (m.step.1.2 _ (sub _ r)).1 v.1
    (((k x (sub _ r)).trans (w.fixed x r)).trans v.2.symm)

theorem localMove.nonstationary (m : localMove V δ W H κ ℓ θ R Y j A) (h : V.mem κ A) :
    ¬∃ u, V.Map u V.omega A ∧ V.Onto u V.omega A := by
  rintro ⟨u,p,r⟩
  have edge : NominalEdgeAt V A m.T m.f := by
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,m.issuer,m.edge⟩
  have e := (actual_aligned_stationary m.before m.after m.step.1 edge p r).2 κ h
  have x := (m.jumps h).2.2.1
  rw [e] at x
  have y : V.mem κ (V.pair κ κ) := (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  obtain ⟨z,q,a⟩ := V.laws.foundation _ (nonempty_set y)
  have e' : z = κ := ((V.laws.pair_spec _ _ _).mp q).elim id id
  subst z
  exact a _ x y


end IU13B2.Dyadic.InternalTree.Loom
