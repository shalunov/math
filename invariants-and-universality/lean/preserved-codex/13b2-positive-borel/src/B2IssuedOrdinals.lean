import B2ReadFirstCoordinate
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

theorem oneSeedAt (c : SelectedCoordinates V ℓ κ I O' N D P X) (l : V.mem x ℓ) :
    ∃ s, V.mem s I ∧ V.mem V.empty (V.app N s) ∧ V.atPair s V.empty x := by
  obtain ⟨s,q'⟩ := intrinsic_seed_constant_map (D := V.succ V.empty) l
  have z : ∀ i, V.mem i (V.succ V.empty) → i = V.empty :=
    fun i b => ((V.mem_succ _ _).mp b).resolve_left (V.laws.empty_spec i)
  have e := q'.2 _ (at_top _ _)
  have t : V.mem s I := (c.members _).mpr
    ⟨⟨_,V.laws.infinity.1.2 _ V.laws.infinity.1.1,q'.1⟩,
      fun i j _ h p => (z _ (pair_domain q'.1.map h).1).trans (z _ (pair_domain q'.1.map p).1).symm⟩
  exact ⟨s,t,(pair_domain (c.labels _ t) e).1,e⟩

theorem issuer_ordinals (w : NominalIssuer V δ W H κ ℓ θ A R Y j)
    (o : SelectedOriginal V (V.app W δ) H κ ℓ θ A R Y j I O' N D P F L J Q S' T C' B f)
    (c : SelectedShortCarrier V (V.app W δ) κ A I D S' Q B T f j K Z V₀ E₁ E₂ G W₀ q)
    (contains : V.sub κ A) :
    ∃ b, Elementary V T (V.app j A) b ∧
      (∀ x, V.mem x ℓ → ∃ y, V.mem y T ∧ V.app b y = x) ∧
      ∀ x, V.mem x A → V.app b (V.app f x) = V.app j x := by
  obtain ⟨b,el,ev,sq⟩ := issuer_values w o c
  refine ⟨b,el,?_,sq⟩
  intro x h
  have co := o.seeds.coordinates
  obtain ⟨s,u,i,z⟩ := oneSeedAt co h
  obtain ⟨g,m,p⟩ := coordReads.select (co.stock _ u) contains i
  have l := issuer_below w
  have tx := w.r.trans w.θo (at_top _ _)
  have dx := (co.domains.2 _ u).1
  have gx := l _ (rank_map_mem w.h w.v dx w.ax m)
  have mm := elementary_literal_map_image w.el tx w.ty (l _ dx) (l _ w.ax) gx m
  have a := (o.sections _ u).1
  have r := mm.2 _ a
  have zero := (ord_mem w.h.1.1 w.kδ).1 _ w.ωκ _ V.laws.infinity.1.1
  have kx := l _ (w.v.ordinals w.h.1.1 (at_top _ _) _ w.kδ)
  have e := coordReads.image w.el tx w.ty gx (tx _ kx _ zero) p
    (w.ty _ (w.el.1.2 _ (l _ dx)).1 _ a) (w.ty _ (w.el.1.2 _ (l _ w.ax)).1 _ r.1) r.2
  rw [w.fixed _ zero] at e
  have gs := ((o.diagrams.rows _ u).2.stock _).mpr m
  exact ⟨_,(c.map.2 _ (c.scalar _ u _ gs).1).1,
    (ev s u g gs).trans ((map_at (co.labels _ u) e).symm.trans (map_at (co.labels _ u) z))⟩


end IU13B2.Dyadic.InternalTree.Loom
