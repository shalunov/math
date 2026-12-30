import B2RankPacket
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

/-- The literal finite node test. Slot zero pairs the tree and the
    ordinal word. The next slots give the length and the two bit words. -/
def playEntry : SharpBoundedFormula :=
  .someMem 0 (.someMem 0 (.someMem 1 (.someMem 1 (.someMem 0 (.someMem 0
    (.someMem 0 (.someMem 0 ((sharpBOrdered 8 6 5).and
      ((sharpBOrdered 4 9 2).and ((sharpBOrdered 2 10 0).and (sharpBOrdered 0 11 5)))))))))))

theorem playEntry.test (s : Nat → V.obj) (q : s 0 = V.ordered X f) :
    playEntry.sat V s ↔ V.mem (V.ordered (s 1) (V.ordered (s 2) (V.ordered (s 3) f))) X := by
  unfold playEntry
  simp only [SharpBoundedFormula.sat_someMem,SharpBoundedFormula.sat_and,
    sharp_bordered_sat,push,q]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,z,_,_,_,_,_,_,_,_,y,rfl,rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj y
    exact z
  intro z
  have right (x y : V.obj) : V.mem (V.pair x y) (V.ordered x y) :=
    (V.laws.pair_spec _ _ _).mpr (.inr rfl)
  have l (x y : V.obj) : V.mem x (V.pair x y) := (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  have r (x y : V.obj) : V.mem y (V.pair x y) := (V.laws.pair_spec _ _ _).mpr (.inr rfl)
  exact ⟨_,right _ _,_,l _ _,_,r _ _,_,z,_,right _ _,_,r _ _,_,right _ _,_,r _ _,
    rfl,rfl,rfl,rfl⟩


end IU13B2.Dyadic.InternalTree.Loom
