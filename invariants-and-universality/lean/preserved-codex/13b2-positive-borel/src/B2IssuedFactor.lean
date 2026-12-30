import B2IssuedProjection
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

theorem issuer_values (w : NominalIssuer V δ W H κ ℓ θ A R Y j)
    (o : SelectedOriginal V (V.app W δ) H κ ℓ θ A R Y j I O' N D P F L J Q S' T C' B f)
    (c : SelectedShortCarrier V (V.app W δ) κ A I D S' Q B T f j K Z V₀ E₁ E₂ G W₀ q) :
    ∃ b, Elementary V T (V.app j A) b ∧
      (∀ s, V.mem s I → ∀ g, V.mem g (V.app S' s) →
        V.app b (V.app q (V.ordered g s)) = V.app (V.app j g) s) ∧
      ∀ x, V.mem x A → V.app b (V.app f x) = V.app j x := by
  obtain ⟨id₀,m,i⟩ := issuer_id w o
  have t := w.r.trans w.θo (at_top _ _)
  have sub := issuer_below w
  have base := o.seeds.coordinates
  have sec (s) (u : V.mem s I) : V.mem (V.app id₀ s) (V.app j (V.app D s)) ∧
      ∀ a, V.sub a (V.app D s) → (V.mem a (V.app F s) ↔ V.mem (V.app id₀ s) (V.app j a)) := by
    rw [i _ u]
    exact ⟨(o.sections _ u).1,fun _ l => ((o.sections _ u).2 _).trans (and_iff_right l)⟩
  have proj (s z) (u : V.mem s I) (v : V.mem z I) (r : V.atPair O' s z) :
      V.app (V.app j (V.app P (V.ordered s z))) (V.app id₀ z) = V.app id₀ s := by
    rw [i _ u,i _ v]
    exact issuer_projection w o u v r
  obtain ⟨b,el,h⟩ := actual_aligned_old_values (reflexiveInclusion V) w o c w.el t w.ty sub m sec proj
  have ev : ∀ s, V.mem s I → ∀ g, V.mem g (V.app S' s) →
      V.app b (V.app q (V.ordered g s)) = V.app (V.app j g) s := by
    intro s l g v
    exact (h s l g v).trans (congrArg (V.app (V.app j g)) (i _ l))
  refine ⟨b,el,ev,?_⟩
  intro x p
  have u := base.start
  obtain ⟨g,r⟩ := intrinsic_seed_constant_map (D := V.app D V.empty) p
  have d := (base.domains.2 _ u).1
  have gx := sub _ (rank_map_mem w.h w.v d w.ax r.1.map)
  have gs := ((o.diagrams.rows _ u).2.stock _).mpr r.1.map
  have h' := actual_selected_constant_image w.el t w.ty (sub _ d) (sub _ w.ax) gx p r
  rw [o.constants _ u _ _ p r,← (c.scalar _ u _ gs).2,ev _ u _ gs,
    map_at h'.1.map (h'.2 _ (o.sections _ u).1)]


end IU13B2.Dyadic.InternalTree.Loom
