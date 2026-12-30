import B2RelativeTraceMembership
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


def frontBlock (V : ZFCModel.{0}) (U P D F : V.obj) :=
  V.sub D U ∧ V.sub F P ∧ ∀ x y, V.mem x U → V.mem y P →
    V.sub x y → (V.mem x D ↔ V.mem y F)

theorem frontBlock.value (s : V.Map x n X) (t : V.Map y m X) (h : V.sub x y)
    (l : V.mem i n) : V.app x i = V.app y i :=
  (map_at t (h _ (s.2 _ l).2)).symm

theorem frontBlock.atom {flag : Prop}
    (s : codes V n X U) (t : codes V m X P) (a : V.mem i n) (b : V.mem j n)
    (l : IU13B1.Large.atom V U D i j flag) (r : IU13B1.Large.atom V P F i j flag) :
    frontBlock V U P D F := by
  refine ⟨fun _ w => ((l _).mp w).1,fun _ w => ((r _).mp w).1,?_⟩
  intro x y d f sub
  have e {i} (h : V.mem i n) := frontBlock.value ((s _).mp d) ((t _).mp f) sub h
  rw [l,r,and_iff_right d,and_iff_right f,e a,e b]

theorem frontBlock.minus (h : frontBlock V U P D F)
    (l : IU13B1.Large.minus V U D A) (r : IU13B1.Large.minus V P F B) :
    frontBlock V U P A B := by
  refine ⟨fun _ w => ((l _).mp w).1,fun _ w => ((r _).mp w).1,?_⟩
  intro x y d f sub
  rw [l,r,and_iff_right d,and_iff_right f,h.2.2 _ _ d f sub]

theorem frontBlock.meet (h : frontBlock V U P D F) (k : frontBlock V U P A B)
    (l : IU13B1.Large.meet V D A R) (r : IU13B1.Large.meet V F B W) :
    frontBlock V U P R W := by
  refine ⟨fun _ w => h.1 _ ((l _).mp w).1,fun _ w => h.2.1 _ ((r _).mp w).1,?_⟩
  intro x y d f sub
  rw [l,r,h.2.2 _ _ d f sub,k.2.2 _ _ d f sub]

end IU13B2.Dyadic.InternalTree.Loom
