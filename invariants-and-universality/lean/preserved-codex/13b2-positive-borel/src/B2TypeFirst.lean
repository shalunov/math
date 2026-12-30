import B2PlayCap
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

variable {L₀ : (Nat → V.obj) → V.obj → V.obj → Prop}

def firstTypeLevel (V : ZFCModel.{0}) (L₀ : (Nat → V.obj) → V.obj → V.obj → Prop)
    (s : Nat → V.obj) (T i : V.obj) :=
  L₀ s T i ∧ ∀ j, V.mem j i → ¬ L₀ s T j

def definableTypes (V : ZFCModel.{0}) (L₀ : (Nat → V.obj) → V.obj → V.obj → Prop) :=
  ∀ (d x y : Nat), V.D (fun s => L₀ (fun k => s (k+d)) (s x) (s y))

theorem definableTypes.first (h : definableTypes V L₀) :
    definableTypes V (firstTypeLevel V L₀) := by
  intro d x y
  unfold firstTypeLevel
  apply D.both (h d x y)
  apply D.every
  apply D.imp
  · sets16410
  exact D.neg (h (d+1) (x+1) 0)

theorem definableTypes.choose (h : definableTypes V L₀)
    (a : ∀ T i, L₀ s T i → V.Ordinal i) (l : L₀ s T i) :
    ∃ j, firstTypeLevel V L₀ s T j := by
  obtain ⟨B,d⟩ := V.cut (V.succ i) (push T s)
    (fun u => L₀ (fun k => u (k+2)) (u 1) (u 0)) (h 2 1 0)
  change ∀ y, V.mem y B ↔ V.mem y (V.succ i) ∧ L₀ s T y at d
  obtain ⟨b,bb,r⟩ := V.laws.foundation B (nonempty_set ((d _).mpr ⟨at_top _ _,l⟩))
  obtain ⟨u,v⟩ := (d _).mp bb
  exact ⟨b,v,fun j k y => r _ k ((d _).mpr ⟨(ordinal_succ_native (a _ _ l)).1 _ u _ k,y⟩)⟩

theorem firstTypeLevel.eq (a : ∀ T i, L₀ s T i → V.Ordinal i)
    (p : firstTypeLevel V L₀ s T i) (q : firstTypeLevel V L₀ s T j) : i = j := by
  rcases ord_trichotomy_native (a _ _ p.1) (a _ _ q.1) with r|r|r
  · exact r
  · exact (q.2 _ r p.1).elim
  · exact (p.2 _ r q.1).elim


end IU13B2.Dyadic.InternalTree.Loom
