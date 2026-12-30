import B2OwnShiftDelay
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


theorem delayedTree.make (V : ZFCModel.{0}) (ξ X : V.obj) :
    ∃ Y, delayedTree V ξ X Y := by
  obtain ⟨I,u⟩ := V.cartesian V.omega ξ
  obtain ⟨A,r⟩ := V.cartesian (C V) (V.power I)
  obtain ⟨B,s⟩ := V.cartesian (C V) A
  obtain ⟨D,t⟩ := V.cartesian V.omega B
  obtain ⟨Y,y⟩ := V.cut D (push V.empty (push ξ (V.env X)))
    (fun s => ∃ n a b f, s 0 = boardNode V n a b f ∧ V.sub a n ∧ V.sub b n ∧ V.Map f n (s 2) ∧
      oneLater V (s 1) (s 2) (s 3) n a b f)
    (by unfold oneLater offsetBits takeBits; simp only [boardNode.hit]; simp only [boardNode.parts]; sets16410)
  change ∀ z, V.mem z Y ↔ V.mem z D ∧ ∃ n a b f, z = boardNode V n a b f ∧
    V.sub a n ∧ V.sub b n ∧ V.Map f n ξ ∧ oneLater V V.empty ξ X n a b f at y
  refine ⟨Y,?_⟩
  intro n a b f
  rw [y]
  constructor
  · rintro ⟨v,_,_,_,_,eq,h,j,k,l⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := boardNode.inj eq
    exact ⟨((product_entry t _ _).mp v).1,h,j,k,l⟩
  rintro ⟨w,h,j,k,l⟩
  refine ⟨?_,_,_,_,_,rfl,h,j,k,l⟩
  have sub := V.omega_ord.1 _ w
  have sm (x) (g : V.sub x n) : V.mem x (C V) :=
    (V.laws.power_spec _ _).mpr (fun _ q => sub _ (g _ q))
  refine (product_entry t _ _).mpr ⟨w,(product_entry s _ _).mpr ⟨sm _ h,
    (product_entry r _ _).mpr ⟨sm _ j,(V.laws.power_spec _ _).mpr ?_⟩⟩⟩
  intro z p
  obtain ⟨i,q,rfl⟩ := k.1 _ p
  exact (product_entry u _ _).mpr ⟨sub _ q,(k.2 _ q).1⟩

end IU13B2.Dyadic.InternalTree.Loom
