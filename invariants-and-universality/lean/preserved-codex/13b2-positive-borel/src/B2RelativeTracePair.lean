import B2RelativeTraceRibbon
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


theorem ampleCarrier.twoRows {g : V.obj} (h : ampleCarrier V η H X)
    (k₀ : V.mem K (V.app H η)) (m : V.mem f X) (n : V.mem g X)
    (l : localRow V X K D f) (r : localRow V X K P g) :
    ∃ B p q c, fiberCharts V X (V.app H η) B p q c ∧
      (∀ i x, V.atPair f i x → V.mem x B) ∧ (∀ i x, V.atPair g i x → V.mem x B) := by
  obtain ⟨E,e⟩ := V.cartesian (V.power K) (V.pair X X)
  obtain ⟨W,w⟩ := subtreeRoster.build V X X K E
  have tr := (h.stocks _ k₀).tr
  have ex := h.contains _ k₀
  have row {U f} (u : V.mem f X) (t : localRow V X K U f) : V.mem (V.ordered f K) W :=
    (w.2 _ u _ ex).mpr ⟨U,X,(e _).mpr ⟨_,_,(V.laws.power_spec _ _).mpr t.1,
      (V.laws.pair_spec _ _ _).mpr (.inl rfl),rfl⟩,ex,t.1,t.map tr⟩
  obtain ⟨B,Q,d⟩ := h.envelope k₀ w (row m l) (row n r)
  obtain ⟨p,q,c,a⟩ := d.charts h.large h.base tr
  exact ⟨_,_,_,_,a,d.left _ _ rfl,d.right _ _ rfl⟩

theorem transportGraph.pair {g : V.obj} (r : transportGraph V p f i)
    (s : transportGraph V q g j) (m : V.Map p X A) (n : V.Map q X A)
    (l : V.Map f D X) (t : V.Map g P X)
    (u : ∀ k x, V.atPair f k x → V.mem x B)
    (e : ∀ x y, V.mem x B → V.mem y X → (V.mem (V.app p x) (V.app q y) ↔ V.mem x y)) :
    sameRows V f i g j := by
  intro k x a v y b
  have w := (pair_domain t b).2
  exact ⟨_,(r _ _).mpr ⟨_,a,(m.2 _ (pair_domain l a).2).2⟩,
    _,(s _ _).mpr ⟨_,b,(n.2 _ w).2⟩,(e _ _ (u _ _ a) w).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
