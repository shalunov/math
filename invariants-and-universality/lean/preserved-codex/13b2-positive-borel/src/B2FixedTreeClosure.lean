import B2FixedTreeShort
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

/-- Closure of an inner rank relative to its containing model. No
    comparison with functions outside the containing model is needed. -/
def fixedClosed (V : ZFCModel.{0}) (X Q : V.obj) : Prop :=
  (∀ a, V.mem a Q → ∀ b, V.mem b Q → ∃ C, V.mem C Q ∧
    ∀ f, V.mem f X → V.Map f a b → V.mem f C) ∧
  ∀ B, V.mem B Q → ∀ f, V.mem f X →
    (∀ t, V.mem t f → ∃ x y, t = V.ordered x y ∧ V.mem x B ∧ V.mem y Q) →
    (∀ x y, V.atPair f x y → ∀ a z, V.atPair f a z → x = a → z = y) → V.mem f Q

theorem fixedClosed.rank (h : Inaccessible V η) (v : levels V η H)
    (X : V.obj) : fixedClosed V X (V.app H η) := by
  constructor
  · intro a u b w
    obtain ⟨P,p⟩ := V.cartesian a b
    refine ⟨_,rank_power_mem h v (column_product h v u w p),?_⟩
    intro f _ m
    apply (V.laws.power_spec _ _).mpr
    intro t r
    obtain ⟨x,l,rfl⟩ := m.1 t r
    exact (product_entry p _ _).mpr ⟨l,(m.2 x l).1⟩
  intro B bx f _ u e
  obtain ⟨D,t⟩ := V.cut B (V.env f) (fun s => ∃ y, V.atPair (s 1) (s 0) y) (by sets16410)
  change ∀ x, V.mem x D ↔ V.mem x B ∧ ∃ y, V.atPair f x y at t
  have d := rank_subset_mem v bx (show V.sub D B from fun _ j => ((t _).mp j).1)
  have m : LevyGraph V f D (V.app H η) := by
    constructor
    · intro w r
      obtain ⟨a,b,rfl,i,j⟩ := u _ r
      exact ⟨a,b,(t _).mpr ⟨i,b,r⟩,j,rfl⟩
    intro x l
    obtain ⟨_,y,r⟩ := (t _).mp l
    obtain ⟨i,j,z,_,q⟩ := u _ r
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) z
    exact ⟨_,q,r,fun z l => e _ _ r _ _ l rfl⟩
  obtain ⟨C,y,g⟩ := rank_image_closed h v d m.map
  exact rank_map_mem h v d y (f:=f) ⟨m.map.1,fun _ w =>
    ⟨(g _).mpr ⟨_,w,(m.map.2 _ w).2⟩,(m.map.2 _ w).2⟩⟩

theorem fixedClosed.image (p : fixedClosed V X Q) (e : Elementary V X Y j)
    (a : V.isTrans X) (b : V.isTrans Y) (q : V.mem Q X) :
    fixedClosed V Y (V.app j Q) := by
  have t : relativeTicket V (fun X s => fixedClosed V X (s 0)) := by
    unfold fixedClosed
    repeat' first | apply relativeTicket.map | apply relativeTicket.both | apply relativeTicket.each |
      apply relativeTicket.inside | apply relativeTicket.hit | apply relativeTicket.imp |
      apply relativeTicket.mem | apply relativeTicket.eachEdge |
      apply relativeTicket.unpair | apply relativeTicket.eq
  exact (t.move (s:=fun _ => Q) e a b 1 q (fun _ _ => q)).mp p

end IU13B2.Dyadic.InternalTree.Loom
