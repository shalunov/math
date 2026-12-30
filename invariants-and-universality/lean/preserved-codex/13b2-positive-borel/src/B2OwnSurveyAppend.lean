import B2OwnSurveyUnpack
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


theorem markedTuple.append (g : markedTuple V J i n z) (d : V.mem j J)
    (e : ¬V.mem j i) (a : ∀ k, V.mem k n → V.mem (V.app z k) j)
    (w : V.mem n V.omega) : markedTuple V J i (V.succ n) (recordAdd V z n j) := by
  refine ⟨recordAdd.map g.1 d,?_,?_⟩
  · intro k l
    rcases (V.mem_succ _ _).mp l with f|rfl
    · rw [recordAdd.before g.1 d f]
      exact g.2.1 _ f
    rwa [recordAdd.last g.1 d]
  intro k l b c h
  rcases (V.mem_succ _ _).mp c with m|rfl
  · have r := (ord_mem V.omega_ord w).1 _ m _ h
    rw [recordAdd.before g.1 d r,recordAdd.before g.1 d m]
    exact g.2.2 _ _ r m h
  rw [recordAdd.before g.1 d h,recordAdd.last g.1 d]
  exact a _ h

theorem maskSelect.append (p : maskSelect V m n P Q z a)
    (d : V.Map z n J) (b : V.mem j J) : maskSelect V m n P Q (recordAdd V z n j) a := by
  intro i k
  apply (p i k).imp_right
  intro s
  exact ⟨s.1,s.2.trans (recordAdd.before d b s.1).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
