import B2EntryBody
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

def playSlot (V : ZFCModel.{0}) (j : Nat) := sharpTag V (if j = 0 then 2 else j+4)

def entryArgs (V : ZFCModel.{0}) (z n a b : V.obj) :=
  V.atPair z (sharpTag V 0) n ∧ V.atPair z (sharpTag V 1) a ∧ V.atPair z (sharpTag V 2) b

theorem playSlot.shift (p : sharpAssignmentPush V z f x)
    {d : Nat} (h : V.atPair z (sharpTag V d) y) : V.atPair f (sharpTag V (d+1)) y :=
  p.2 _ _ _ (emCompiler_sharp_tag_natural V d) (by rw [sharpTag]) h

theorem entryArgs.make (r : V.mem n U) (s : V.mem a U) (t : V.mem b U) :
    ∃ z, V.Map z V.omega U ∧ entryArgs V z n a b := by
  obtain ⟨u,p,_⟩ := constant_assignment t
  obtain ⟨v,q,h⟩ := sharp_assignment_push_exists t p
  obtain ⟨w,l,y⟩ := sharp_assignment_push_exists s q
  obtain ⟨z,m,k⟩ := sharp_assignment_push_exists r l
  have b₀ : V.atPair v (sharpTag V 0) b := by rw [sharpTag]; exact h.1
  have a₀ : V.atPair w (sharpTag V 0) a := by rw [sharpTag]; exact y.1
  exact ⟨z,m,by rw [sharpTag]; exact k.1,playSlot.shift k a₀,playSlot.shift k (playSlot.shift y b₀)⟩

theorem entryArgs.read (r : entryArgs V z n a b)
    (k : sharpAssignmentPush V z F κ) (d : sharpAssignmentPush V F H δ)
    (x : sharpAssignmentPush V H Y (V.ordered X f)) (e : sharpAssignmentPush V Y L β)
    (s : sharpAssignmentPush V L R V.empty) (m : V.Map R V.omega U) :
    V.app R (playSlot V 0) = V.ordered X f ∧ V.app R (playSlot V 1) = n ∧
      V.app R (playSlot V 2) = a ∧ V.app R (playSlot V 3) = b := by
  have t : V.atPair Y (sharpTag V 0) (V.ordered X f) := by rw [sharpTag]; exact x.1
  have v {j : Nat} {u} (h : V.atPair z (sharpTag V j) u) :=
    map_at m (playSlot.shift s (playSlot.shift e (playSlot.shift x (playSlot.shift d (playSlot.shift k h)))))
  exact ⟨map_at m (playSlot.shift s (playSlot.shift e t)),v r.1,v r.2.1,v r.2.2⟩


end IU13B2.Dyadic.InternalTree.Loom
