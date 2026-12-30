import B2OwnShiftCongruence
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


theorem risingTuple.selectRows (o : V.Ordinal κ) (s : V.sub X κ)
    (w : V.mem n V.omega) (r : risingTuple V n X z) (l : V.Onto z n X)
    (v : risingTuple V m X y) :
    ∃ p, risingTuple V m n p ∧ ∀ k, V.mem k m → V.app z (V.app p k) = V.app y k := by
  obtain ⟨_,q⟩ := V.relate m n (push z (V.env y))
    (fun s => ∃ a, V.atPair (s 2) (s 1) a ∧ V.atPair (s 3) (s 0) a) (by sets16410)
  change V.Rel m n _ (fun i j => ∃ a, V.atPair z j a ∧ V.atPair y i a) at q
  obtain ⟨p,b,e⟩ := select q (by
    intro i t
    obtain ⟨j,d,h⟩ := l _ (v.1.2 _ t).1
    exact ⟨j,d,_,(r.1.2 _ d).2,h.symm ▸ (v.1.2 _ t).2⟩)
  have eq (k) (t : V.mem k m) : V.app z (V.app p k) = V.app y k := by
    obtain ⟨_,h,k⟩ := e _ t
    exact (map_at r.1 h).trans (map_at v.1 k).symm
  refine ⟨p,⟨b,?_⟩,eq⟩
  intro i j a c d
  have k := v.2 _ _ a c d
  rw [← eq _ a,← eq _ c] at k
  have g := (b.2 _ a).1
  have h := (b.2 _ c).1
  rcases (ord_mem V.omega_ord w).2.2 _ _ g h with t|t|t
  · rw [t] at k
    exact (not_self k).elim
  · exact t
  exact (not_self (o.2.1 _ (s _ (r.1.2 _ g).1) _ (r.2 _ _ h g t) _ k)).elim

theorem risingTuple.sampleRows (r : risingTuple V m n p) (t : risingTuple V n J z) :
    ∃ q, risingTuple V m J q ∧ shortComposite V p z q ∧ shortRealizes V m p z q :=
  (show blockPlacement V n J z from ⟨t.1,t.2⟩).pull r

end IU13B2.Dyadic.InternalTree.Loom
