import B2OwnStepChild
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


/-- Read the fixed lower-rank formula at any internal argument, including
    arguments with no correctly typed decoder tuple. -/
def rawLower (V : ZFCModel.{0}) (B : V.obj) (t : Nat → V.obj) (β X δ z : V.obj) :=
  ∃ x0, V.atPair z (t 0) x0 ∧
  ∃ x1, V.atPair z (t 1) x1 ∧
  ∃ x2, V.atPair z (t 2) x2 ∧
  ∃ x3, V.atPair z (t 3) x3 ∧
  ∃ x4, V.atPair z (t 4) x4 ∧
  ∃ x5, V.atPair z (t 5) x5 ∧
  ∃ x6, V.atPair z (t 6) x6 ∧
  ∃ x7, V.atPair z (t 7) x7 ∧
  ∃ x8, V.atPair z (t 8) x8 ∧
  ∃ x9, V.atPair z (t 9) x9 ∧
  ∃ x10, V.atPair z (t 10) x10 ∧
  ∃ x11, V.atPair z (t 11) x11 ∧
  ∃ x12, V.atPair z (t 12) x12 ∧
  rowTest V B β X δ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12

theorem rawLower.ticket (V : ZFCModel.{0}) (e : Nat → Nat) (b x d z : Nat) :
    relativeTicket V (fun B s => rawLower V B (s ∘ e) (s b) (s x) (s d) (s z)) := by
  unfold rawLower Function.comp
  iterate 13 apply relativeTicket.output
  exact rowTest.ticket V (b+13) (x+13) (d+13) 12 11 10 9 8 7 6 5 4 3 2 1 0

theorem rawLower.read {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : V.obj}
    (m : V.Map z V.omega A)
    (z0 : V.atPair z (sharpTag V 0) x0)
    (z1 : V.atPair z (sharpTag V 1) x1)
    (z2 : V.atPair z (sharpTag V 2) x2)
    (z3 : V.atPair z (sharpTag V 3) x3)
    (z4 : V.atPair z (sharpTag V 4) x4)
    (z5 : V.atPair z (sharpTag V 5) x5)
    (z6 : V.atPair z (sharpTag V 6) x6)
    (z7 : V.atPair z (sharpTag V 7) x7)
    (z8 : V.atPair z (sharpTag V 8) x8)
    (z9 : V.atPair z (sharpTag V 9) x9)
    (z10 : V.atPair z (sharpTag V 10) x10)
    (z11 : V.atPair z (sharpTag V 11) x11)
    (z12 : V.atPair z (sharpTag V 12) x12) :
    rawLower V B (sharpTag V) β X δ z ↔
      rowTest V B β X δ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 := by
  refine ⟨?_,fun h => ⟨_,z0,_,z1,_,z2,_,z3,_,z4,_,z5,_,z6,_,z7,_,z8,_,z9,_,z10,_,z11,_,z12,h⟩⟩
  rintro ⟨_,y0,_,y1,_,y2,_,y3,_,y4,_,y5,_,y6,_,y7,_,y8,_,y9,_,y10,_,y11,_,y12,h⟩
  obtain rfl := (map_at m y0).symm.trans (map_at m z0)
  obtain rfl := (map_at m y1).symm.trans (map_at m z1)
  obtain rfl := (map_at m y2).symm.trans (map_at m z2)
  obtain rfl := (map_at m y3).symm.trans (map_at m z3)
  obtain rfl := (map_at m y4).symm.trans (map_at m z4)
  obtain rfl := (map_at m y5).symm.trans (map_at m z5)
  obtain rfl := (map_at m y6).symm.trans (map_at m z6)
  obtain rfl := (map_at m y7).symm.trans (map_at m z7)
  obtain rfl := (map_at m y8).symm.trans (map_at m z8)
  obtain rfl := (map_at m y9).symm.trans (map_at m z9)
  obtain rfl := (map_at m y10).symm.trans (map_at m z10)
  obtain rfl := (map_at m y11).symm.trans (map_at m z11)
  obtain rfl := (map_at m y12).symm.trans (map_at m z12)
  exact h

end IU13B2.Dyadic.InternalTree.Loom
