import B2TargetStocks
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

/-- A single member of the second power set with no indicated
    membership code, by diagonalization inside V. -/
theorem targetDiagonal (jm : V.Map j A Y) (sub : V.sub (V.power P) A)
    (u : V.Product (V.power U) (V.power P) T)
    (bound : V.AtMost T (V.power ℓ)) :
    ∃ y, V.mem y (V.power (V.power ℓ)) ∧
      ∀ s C, V.mem s (V.power U) → V.mem C (V.power P) →
      ¬ (∀ x, V.mem x (V.power ℓ) → (V.mem x y ↔ V.atPair (V.app j C) s x)) := by
  obtain ⟨b,m,i⟩ := bound
  obtain ⟨D,h⟩ := V.cut (V.power ℓ) (push b (push T (V.env j)))
    (fun v => ∃ w s C r, V.mem w (v 2) ∧ w = V.ordered s C ∧ V.atPair (v 1) w (v 0) ∧
      V.atPair (v 3) C r ∧ ¬V.atPair r s (v 0)) (by sets16410)
  change ∀ x, V.mem x D ↔ V.mem x (V.power ℓ) ∧ ∃ w s C r, V.mem w T ∧
    w = V.ordered s C ∧ V.atPair b w x ∧ V.atPair j C r ∧ ¬ V.atPair r s x at h
  refine ⟨D,(V.laws.power_spec _ _).mpr (fun _ y => ((h _).mp y).1),?_⟩
  intro s C a c hit
  have w := (product_entry u _ _).mpr ⟨a,c⟩
  obtain ⟨x,q⟩ := m.2 _ w
  have no (d : V.mem (V.app b (V.ordered s C)) D) : False := by
    obtain ⟨_,w',s',C',r,v,rfl,e,p,n⟩ := (h _).mp d
    obtain ⟨rfl,rfl⟩ := ordered_inj (i _ _ v w (map_at m e))
    rw [← map_at jm p] at n
    exact n ((hit _ x).mp d)
  exact no ((h _).mpr ⟨x,_,s,C,_,w,rfl,q,(jm.2 _ (sub _ c)).2,fun z => no ((hit _ x).mpr z)⟩)


end IU13B2.Dyadic.InternalTree.Loom
