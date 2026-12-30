import B2OwnSurveyMask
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


def maskSelect (V : ZFCModel.{0}) (m n P Q z a : V.obj) :=
  ∀ i, V.mem i m → (V.app Q i = n ∧ V.app a i = V.app P i) ∨
    (V.mem (V.app Q i) n ∧ V.app a i = V.app z (V.app Q i))

theorem maskFits.fixed (f : maskFits V Y m n Q z t₀ a b) (w : V.mem m V.omega)
    (u : V.mem y Y) (am : V.Map a V.omega U) (q : V.Map Q m (V.succ n)) :
    ∃ P, V.Map P m Y ∧ maskSelect V m n P Q z a ∧ maskSelect V m n P Q t₀ b := by
  obtain ⟨_,r⟩ := V.relate m Y (push a (push Q (V.env n)))
    (fun s => V.atPair (s 3) (s 0) (s 4) → V.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change V.Rel m Y _ (fun i x => V.atPair Q i n → V.atPair a i x) at r
  obtain ⟨P,d,g⟩ := select r (by
    intro i l
    rcases f _ l with p|p
    · exact ⟨_,p.2.2,fun _ => (am.2 _ (V.omega_ord.1 _ w _ l)).2⟩
    exact ⟨_,u,fun e => (no_self_at _ ((map_at q e) ▸ p.1 : V.mem n n)).elim⟩)
  have same i (l : V.mem i m) (k : V.app Q i = n) := map_at am (g _ l (k ▸ (q.2 _ l).2))
  refine ⟨P,d,fun i l => ?_,fun i l => ?_⟩
  · exact (f _ l).imp (fun h => ⟨h.1,same _ l h.1⟩) fun h => ⟨h.1,h.2.1⟩
  exact (f _ l).imp (fun h => ⟨h.1,h.2.1.symm.trans (same _ l h.1)⟩) fun h => ⟨h.1,h.2.2⟩

end IU13B2.Dyadic.InternalTree.Loom
