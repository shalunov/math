import B2LocalRepeat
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

theorem localPlayPair.definable (V : ZFCModel.{0}) : definableTypes V (localPlayPair V) := by
  intro d x y
  unfold localPlayPair
  apply D.both
  · sets16410
  apply D.both
  · unfold playCap Sets.Ordinal Sets.isTrans
    apply D.some
    apply D.both
    · sets16410
    obtain ⟨p,r⟩ : V.D (fun s => V.mem (s 0) (s (y+1)) ∨ s 0 = s (y+1)) := by sets16410
    exact ⟨p,fun s => (r s).trans (V.mem_succ _ _).symm⟩
  apply D.some
  exact D.both (playType.definable V (d+1) 0 (x+1)) (playType.definable V (d+1) 0 (y+1))

def leastPlayPair (V : ZFCModel.{0}) (s : Nat → V.obj) (j i : V.obj) :=
  localPlayPair V s j i ∧ (∀ b, V.mem b i → ∀ a, ¬ localPlayPair V s a b) ∧
    ∀ a, V.mem a j → ¬ localPlayPair V s a i

theorem localPlayPair.least (h : localPlayPair V s j i) :
    ∃ a b, leastPlayPair V s a b := by
  let P := fun (s : Nat → V.obj) (_ b : V.obj) => ∃ a, localPlayPair V s a b
  let R := fun (s : Nat → V.obj) (b a : V.obj) => localPlayPair V s a b
  have d : definableTypes V P := by
    intro d _ y
    exact D.some (localPlayPair.definable V (d+1) 0 (y+1))
  have e : definableTypes V R := fun d x y => localPlayPair.definable V d y x
  have o : ∀ z b, P s z b → V.Ordinal b := by
    rintro z b ⟨a,_,_,_,_,p⟩
    exact p.1
  obtain ⟨b,⟨a,p⟩,q⟩ := d.choose o (T := j) (i := i) ⟨j,h⟩
  have u : ∀ b a, R s b a → V.Ordinal a := by
    rintro b a ⟨_,_,_,p,_⟩
    exact p.1
  obtain ⟨c,l,r⟩ := e.choose u (T := b) (i := a) p
  exact ⟨c,b,l,fun y m x v => q _ m ⟨x,v⟩,r⟩


end IU13B2.Dyadic.InternalTree.Loom
