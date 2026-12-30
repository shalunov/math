import B2WideTransfer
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


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


variable (d₀ : wideCollapse V P A T f k)
include d₀ in
theorem wideCollapse.pair_members (m : V.mem (V.pair x y) A) : V.mem x A ∧ V.mem y A := by
  have h := d₀.hull.elements _ m (Cross.pair_count V x y)
  exact ⟨h _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),h _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

include d₀ in
theorem wideCollapse.pair (m : V.mem (V.pair x y) A) :
    V.app f (V.pair x y) = V.pair (V.app f x) (V.app f y) := by
  obtain ⟨a,b⟩ := d₀.pair_members m
  apply V.laws.ext
  intro z
  rw [d₀.graph.image m,V.laws.pair_spec]
  constructor
  · rintro ⟨i,_,w,rfl⟩
    rcases (V.laws.pair_spec _ _ _).mp w with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  rintro (rfl|rfl)
  · exact ⟨_,a,(V.laws.pair_spec _ _ _).mpr (.inl rfl),rfl⟩
  exact ⟨_,b,(V.laws.pair_spec _ _ _).mpr (.inr rfl),rfl⟩

include d₀ in
theorem wideCollapse.unpack (m : V.mem (V.ordered x y) A) : V.mem x A ∧ V.mem y A :=
  d₀.pair_members (d₀.pair_members m).2

include d₀ in
theorem wideCollapse.ordered (m : V.mem (V.ordered x y) A) :
    V.app f (V.ordered x y) = V.ordered (V.app f x) (V.app f y) := by
  obtain ⟨a,b⟩ := d₀.pair_members m
  exact (d₀.pair m).trans (congrArg₂ V.pair (d₀.pair a) (d₀.pair b))

include d₀ in
theorem wideCollapse.graph_entry (m : V.mem j A) (a : V.mem x A) (b : V.mem y A) :
    V.atPair (V.app f j) (V.app f x) (V.app f y) ↔ V.atPair j x y := by
  have z := d₀.hull.pairs x y a b
  exact (d₀.ordered z ▸ d₀.reflects z m : V.mem (V.ordered (V.app f x) (V.app f y)) (V.app f j) ↔ _)


end IU13B2.Dyadic.InternalTree.Loom
