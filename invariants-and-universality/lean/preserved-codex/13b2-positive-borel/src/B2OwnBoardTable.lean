import B2OwnBoardPair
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


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {M₁ M₂ J₁ J₂ T₁ T₂ k₁ k₂ x₁ y₁ z₁ z₂ X₁ X₂ o₀ o₁ o₂ : V.obj}


structure boardTable (V : ZFCModel.{0}) (δ P S₁ S₂ d G Y R : V.obj) : Prop where
  entries : ∀ s, V.mem s Y ↔ ∃ n x y M₁ J,
    s = boardPoint V V.empty n x y M₁ J ∧ boardCore V P G n x y M₁ J
  moves : ∀ n x y M₁ J, boardCore V P G n x y M₁ J → ∀ m, V.mem m P →
    (V.atPair R (boardPoint V V.empty n x y M₁ J) m ↔
      canIssue V δ V.empty S₁ S₂ d n x y M₁ J m)

theorem coreSet (V : ZFCModel.{0}) (P G : V.obj) :
    ∃ Y, ∀ s, V.mem s Y ↔ ∃ n x y M₁ J,
      s = boardPoint V V.empty n x y M₁ J ∧ boardCore V P G n x y M₁ J := by
  obtain ⟨Y,h⟩ := V.cut G (push V.empty (push V.omega (V.env P)))
    (fun s => ∃ n x y M₁ J,
      s 0 = boardPoint V (s 1) n x y M₁ J ∧ V.mem n (s 2) ∧
      V.sub x n ∧ V.sub y n ∧ V.Map M₁ n (s 3) ∧ V.Map J n (s 3))
    (by simp only [boardPoint.components]; sets16410)
  refine ⟨Y,fun s => ?_⟩
  rw [h]
  change (V.mem s G ∧ ∃ n x y M₁ J, s = boardPoint V V.empty n x y M₁ J ∧
    V.mem n V.omega ∧ V.sub x n ∧ V.sub y n ∧ V.Map M₁ n P ∧ V.Map J n P) ↔ _
  constructor
  · rintro ⟨u,_,_,_,_,_,rfl,w,p,q,r,t⟩
    exact ⟨_,_,_,_,_,rfl,u,w,p,q,r,t⟩
  rintro ⟨_,_,_,_,_,rfl,u,w,p,q,r,t⟩
  exact ⟨u,_,_,_,_,_,rfl,w,p,q,r,t⟩

end IU13B2.Dyadic.InternalTree.Loom
