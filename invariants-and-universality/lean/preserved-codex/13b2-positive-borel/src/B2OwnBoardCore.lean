import B2OwnBoardInk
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


structure boardCore (V : ZFCModel.{0}) (P G n x y M₁ J : V.obj) : Prop where
  valid : V.mem (boardPoint V V.empty n x y M₁ J) G
  time : V.mem n V.omega
  first : V.sub x n
  second : V.sub y n
  issues : V.Map M₁ n P
  answers : V.Map J n P

theorem boardCore.initial (g : V.mem (boardStart V) G₁) (P : V.obj) :
    boardCore V P G₁ V.empty V.empty V.empty V.empty V.empty :=
  ⟨g,V.laws.infinity.1.1,fun _ w => w,fun _ w => w,blankWord _ _,blankWord _ _⟩

theorem boardCore.good (h : boardCore V P G₁ n x y M₁ J)
    (l : V.mem (boardPoint V V.empty (V.succ n) x₁ y₁
      (recordAdd V M₁ n m) (recordAdd V J n r)) G₁)
    (u : V.mem m P) (v : V.mem r P) (a : inkStep V n x x₁) (b : inkStep V n y y₁) :
    boardCore V P G₁ (V.succ n) x₁ y₁ (recordAdd V M₁ n m) (recordAdd V J n r) :=
  ⟨l,V.laws.infinity.1.2 _ h.time,a.2,b.2,recordAdd.map h.issues u,recordAdd.map h.answers v⟩

theorem recordAdd.valueIn (h : V.isTrans P) (v : V.mem (recordAdd V M₁ n x) P) : V.mem x P :=
  (sharp_ambient_ordered_mem_fields h (h _ v _ (show V.mem (V.ordered n x) (recordAdd V M₁ n x)
    from (V.adjoin_iff _ _ _).mpr (.inr rfl)))).2

end IU13B2.Dyadic.InternalTree.Loom
