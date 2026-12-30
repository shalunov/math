import B2OwnIndexMark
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


theorem sizeKappaGood.regular (h : sizeKappaGood V κ)
    (k : V.Card κ) (u : V.mem V.omega κ) : V.Cofinality κ κ := by
  refine ⟨k,?_,?_⟩
  · obtain ⟨R,r⟩ := V.relate κ κ (V.env κ) (fun t => t 0 = t 1) (by sets16410)
    change V.Rel κ κ R (fun x y => x = y) at r
    obtain ⟨f,m,e⟩ := select r (fun i a => ⟨i,a,rfl⟩)
    exact ⟨f,m,fun x a => ⟨x,a,.inl (e _ a)⟩⟩
  rintro d a ⟨f,m,c⟩
  obtain ⟨B,b⟩ := V.cut κ (push d (V.env f))
    (fun t => ∃ i, V.mem i (t 1) ∧ V.atPair (t 2) i (t 0)) (by sets16410)
  change ∀ y, V.mem y B ↔ V.mem y κ ∧ ∃ i, V.mem i d ∧ V.atPair f i y at b
  have l : V.AtMost κ B := h.large_cofinal k u (fun _ t => ((b _).mp t).1) (by
    intro x v
    obtain ⟨i,t,e⟩ := c _ v
    refine ⟨_,(b _).mpr ⟨(m.2 i t).1,i,t,(m.2 i t).2⟩,?_⟩
    intro y
    rcases e with rfl|e
    · exact not_self y
    exact not_self (k.1.2.1 _ v _ y _ e))
  obtain ⟨R,r⟩ := V.relate B d (V.env f) (fun t => V.atPair (t 2) (t 1) (t 0)) (by sets16410)
  change V.Rel B d R (fun y i => V.atPair f i y) at r
  obtain ⟨g,n,e⟩ := select r (fun _ t => ((b _).mp t).2)
  refine smaller k a (V.trans l ⟨g,n,?_⟩)
  intro x y z w p
  exact (map_at m (e _ z)).symm.trans ((congrArg (V.app f) p).trans (map_at m (e _ w)))

end IU13B2.Dyadic.InternalTree.Loom
