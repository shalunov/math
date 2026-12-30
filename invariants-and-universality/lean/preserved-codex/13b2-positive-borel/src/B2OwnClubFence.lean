import B2OwnWordPartition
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


def closesGraph (V : ZFCModel.{0}) (f i : V.obj) :=
  ∀ x, V.mem x i → ∀ y, V.atPair f x y → V.mem y i

theorem omegaOneGood.above (p : omegaOneGood V κ) (h : Inaccessible V κ) (d : V.mem a κ) :
    ∃ i, V.mem i κ ∧ V.mem a i ∧ shiftClosed V i := by
  obtain ⟨_,_,s,b,q,_⟩ := p.partition h d V.empty
  have z := V.laws.omegaOne_spec
  have r := (b.1.2 _ (z.1.1.1 _ z.2.1 _ V.laws.infinity.1.1)).1
  exact ⟨_,s _ r,q _ r⟩

theorem omegaOneGood.fence (p : omegaOneGood V κ) (h : Inaccessible V κ)
    (t : markTower V κ B F X) (m : V.Map f κ κ) :
    ∃ g, V.Map g κ κ ∧ ∀ i, V.mem i κ → V.mem i (V.app g i) ∧
      shiftClosed V (V.app g i) ∧ ∀ x, V.mem x i → V.mem (V.app f x) (V.app g i) := by
  obtain ⟨R,q⟩ := V.relate κ κ (V.env f) (fun s =>
    V.mem (s 0) (s 1) ∧ shiftClosed V (s 1) ∧
      ∀ x, V.mem x (s 0) → ∀ y, V.atPair (s 2) x y → V.mem y (s 1))
    (by unfold shiftClosed shiftGraph shiftRow; sets16410)
  change V.Rel κ κ R (fun i j => V.mem i j ∧ shiftClosed V j ∧
    ∀ x, V.mem x i → ∀ y, V.atPair f x y → V.mem y j) at q
  have o := h.1.1
  obtain ⟨g,w,l⟩ := select q (by
    intro i u
    obtain ⟨v,a,r⟩ := chartRestrict m (o.1 _ u) (fun _ x => x)
    obtain ⟨j,e,z⟩ := t.bound u a
    obtain ⟨b,c,d,y⟩ : ∃ b, V.mem b κ ∧ V.mem i b ∧ V.mem j b ∧ shiftClosed V b := by
      rcases o.2.2 _ _ u e with eq|eq|eq
      · obtain ⟨b,c,d,y⟩ := p.above h u
        exact ⟨b,c,d,eq ▸ d,y⟩
      · obtain ⟨b,c,d,y⟩ := p.above h e
        exact ⟨b,c,o.2.1 _ c _ d _ eq,d,y⟩
      obtain ⟨b,c,d,y⟩ := p.above h u
      exact ⟨b,c,d,o.2.1 _ c _ d _ eq,y⟩
    refine ⟨b,c,d,y.2,?_⟩
    intro x s a l
    rw [← map_at m l,← r _ s]
    exact o.2.1 _ c _ y.1 _ (z x s))
  exact ⟨g,w,fun i a => ⟨(l _ a).1,(l _ a).2.1,fun x b =>
    (l _ a).2.2 _ b _ (m.2 _ (o.1 _ a _ b)).2⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
