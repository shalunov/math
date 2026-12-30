import B2TargetDiagonal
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

def rankSubsetCell (V : ZFCModel.{0}) (X a b : V.obj) :=
  ∀ x, V.mem x X → (V.mem x b ↔ ∀ z, V.mem z X → V.mem z x → V.mem z a)

theorem rankSubsetCell.form (V : ZFCModel.{0}) :
    Adm V (fun X s => rankSubsetCell V X (s 0) (s 1)) := by
  refine (((Emb.member V 2 1).iff (((Emb.member V 3 2).imp
    (Emb.member V 3 0)).all 3)).all 2).congr ?_
  intro X s
  simp (disch := decide) only [rankSubsetCell,Function.update_self,Function.update_of_ne]

theorem rankSubsetCell.image (e : Elementary V X Y j) (tx : V.isTrans X)
    (ty : V.isTrans Y) (a : V.mem A X) (p : V.mem (V.power A) X) (r : V.mem x Y) :
    V.mem x (V.app j (V.power A)) ↔ V.sub x (V.app j A) := by
  have b : rankSubsetCell V X A (V.power A) := by
    intro y yx
    rw [V.laws.power_spec]
    exact ⟨fun q z _ l => q _ l,fun q z l => q _ (tx _ yx _ l) l⟩
  have c : rankSubsetCell V Y (V.app j A) (V.app j (V.power A)) :=
    (e.transfer3 (rankSubsetCell.form V) a p a).mp b
  exact (c x r).trans ⟨fun q _ l => q _ (ty _ r _ l) l,fun q _ _ l => q _ l⟩

theorem rankSubsetCell.fixed (e : Elementary V X Y j) (tx : V.isTrans X)
    (ty : V.isTrans Y) (a : V.mem A X) (p : V.mem (V.power A) X)
    (m : ∀ x, V.mem x A → V.app j x = x) (eq : V.app j A = A)
    (r : V.mem x (V.power A)) : V.app j x = x := by
  have u := tx _ p _ r
  have v := (rankSubsetCell.image e tx ty a p (e.1.2 _ u).1).mp ((e.mem_iff u p).mpr r)
  rw [eq] at v
  apply V.laws.ext
  intro y
  constructor
  · intro q
    have y₀ := v _ q
    exact (e.mem_iff (tx _ a _ y₀) u).mp (by rwa [m _ y₀])
  intro q
  have y₀ := (V.laws.power_spec _ _).mp r _ q
  have t := (e.mem_iff (tx _ a _ y₀) u).mpr q
  rwa [m _ y₀] at t


end IU13B2.Dyadic.InternalTree.Loom
