import B2DecisionSet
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

theorem spelled.unique (a : spelled V f z w) (b : spelled V f z v)
    (fm : V.Map f n F) (c : V.Product V.omega m F) (zm : V.Map z m χ)
    (u : V.Map w n ξ) (t : V.Map v n ξ) : w = v := by
  have eq i (p : V.mem i n) : V.app w i = V.app v i := by
    obtain ⟨j,r,_,d,e⟩ := (c _).mp (fm.2 _ p).1
    have k := (fm.2 _ p).2
    rw [e] at k
    have h := (zm.2 _ d).2
    exact (map_at u (a _ _ _ _ k h)).trans (map_at t (b _ _ _ _ k h)).symm
  apply V.laws.ext
  intro y
  constructor
  · intro l
    obtain ⟨i,d,rfl⟩ := u.1 _ l
    rw [eq _ d]
    exact (t.2 _ d).2
  intro l
  obtain ⟨i,d,rfl⟩ := t.1 _ l
  rw [←eq _ d]
  exact (u.2 _ d).2

def tupleRegion (M : Presentation O) (γ T a b r s n m f χ ξ D : V.obj) :=
  ∀ z, V.Map z m χ → ∀ w, V.Map w n ξ → spelled V f z w →
    (V.mem z D ↔ separatesRanks M γ T a b r s w)

theorem tupleRegion.make [Countable V.obj] (M : Presentation O) (γ T a b r s χ ξ : V.obj)
    (fm : V.Map f n F) (c : V.Product V.omega m F) :
    ∃ D, tupleRegion M γ T a b r s n m f χ ξ D := by
  obtain ⟨C,h⟩ := V.cartesian m χ
  obtain ⟨A,k⟩ := V.cartesian n ξ
  obtain ⟨Q,l⟩ := rankRegion.make M γ T a b r s (V.power A)
  obtain ⟨D,d⟩ := V.cut (V.power C) (push n (push ξ (push Q (V.env f))))
    (fun t => ∃ w, V.Map w (t 1) (t 2) ∧ V.mem w (t 3) ∧ spelled V (t 4) (t 0) w)
    (by
      apply ZFCModel.D.some
      apply ZFCModel.D.both
      · sets16410
      apply ZFCModel.D.both (ZFCModel.D.atom _ _ _)
      refine ZFCModel.D.congr (P := fun s => ∀ i j r k a b,
        a = V.ordered j r → b = V.ordered j k →
        V.atPair (s 5) i a → V.atPair (s 1) r k → V.atPair (s 0) i b) ?_ ?_
      · sets16410
      intro s
      exact ⟨fun v i j r k => v i j r k _ _ rfl rfl,
        fun v i j r k a b e g => by subst a; subst b; exact v i j r k⟩)
  change ∀ z, V.mem z D ↔ V.mem z (V.power C) ∧
    ∃ w, V.Map w n ξ ∧ V.mem w Q ∧ spelled V f z w at d
  refine ⟨D,?_⟩
  intro z zz w ww g₀
  rw [d]
  constructor
  · rintro ⟨_,v,vv,y,g₂⟩
    obtain rfl := g₀.unique g₂ fm c zz ww vv
    exact ((l _).mp y).2
  intro t
  refine ⟨(V.laws.power_spec _ _).mpr ?_,w,ww,(l _).mpr ⟨(V.laws.power_spec _ _).mpr ?_,t⟩,g₀⟩
  · intro x y
    obtain ⟨i,u,rfl⟩ := zz.1 _ y
    exact (product_entry h _ _).mpr ⟨u,(zz.2 _ u).1⟩
  intro x y
  obtain ⟨i,u,rfl⟩ := ww.1 _ y
  exact (product_entry k _ _).mpr ⟨u,(ww.2 _ u).1⟩


end IU13B2.Dyadic.InternalTree.Loom
