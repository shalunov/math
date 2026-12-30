import B2EntryFamily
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

def lawfulWidth (V : ZFCModel.{0}) (o δ Z κ : V.obj) :=
  V.mem κ δ ∧ V.mem o κ ∧ V.Card κ ∧
    ∀ l, V.mem κ l → V.mem l δ → CodeStrength V o δ Z κ l

theorem lawfulWidth.iff :
    lawfulWidth V V.omega δ Z κ ↔ V.mem κ δ ∧ V.mem V.omega κ ∧ V.Card κ ∧
      StrongBelow V δ Z κ := by
  constructor
  · rintro ⟨k,y,h,q⟩
    exact ⟨k,y,h,fun l m n => (strength_code n).mp (q l m n)⟩
  rintro ⟨k,y,h,q⟩
  exact ⟨k,y,h,fun l m n => (strength_code n).mpr (q l m n)⟩

theorem lawfulWidth.code (V : ZFCModel.{0}) (o δ Z κ : Nat) :
    V.D (fun s => lawfulWidth V (s o) (s δ) (s Z) (s κ)) := by
  unfold lawfulWidth
  iterate 2
    apply D.both
    · sets16410
  apply D.both
  · unfold Sets.Card Sets.Ordinal Sets.isTrans Sets.Equinum
    sets16410
  apply D.every
  iterate 2
    apply D.imp
    · sets16410
  obtain ⟨p,h⟩ := strength_form (o+1) (δ+1) (Z+1) (κ+1) 0
  exact ⟨p,h V⟩


end IU13B2.Dyadic.InternalTree.Loom
