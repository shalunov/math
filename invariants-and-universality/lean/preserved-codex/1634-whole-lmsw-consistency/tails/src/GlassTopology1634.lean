import GlassTrace1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Glass
open Tail (Book)
open Palette
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize Within Ranks rankAt ranks)
variable {e f l h n a b c : V.obj}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}
open IU1634.Syntax.LMSW (Square)

variable {U I N D E M w u' i' j' : V.obj}
open IU16410 (FiniteSet)
namespace System
variable {s : System V}

open Syntax.LMSW (ClosedSet Sigma)
abbrev Window (V : ZFCModel.{0}) (F n m x y : V.obj) :=
  ∃ p, V.mem p F ∧ ∃ k l, V.mem k V.omega ∧ V.mem l V.omega ∧
    entry V (opens V p) n m k l ∧ V.mem k x ∧ V.mem l y

theorem closed (h : ∀ x y, V.mem x (V.power V.omega) → V.mem y (V.power V.omega) →
    (V.atPair A x y ↔ ¬ Window V F n m x y)) :
    ClosedSet V.toSets (V.power V.omega) A := by
  intro x y hx hy e
  obtain ⟨p,hp,k,l,hk,hl,w,xk,yl⟩ :=
    Classical.byContradiction (fun q => e ((h _ _ hx hy).mpr q))
  have b : ∃ i, V.mem i V.omega ∧ V.mem k i ∧ V.mem l i := by
    rcases Face.larger V.omega_ord hk hl with a|a
    · exact ⟨_,V.laws.infinity.1.2 _ hk,(V.mem_succ _ _).mpr (.inr rfl),a⟩
    exact ⟨_,V.laws.infinity.1.2 _ hl,a,(V.mem_succ _ _).mpr (.inr rfl)⟩
  obtain ⟨i,hi,ki,li⟩ := b
  exact ⟨_,hi,fun u v hu hv a b t => (h _ _ hu hv).mp t
    ⟨_,hp,_,_,hk,hl,w,(a _ ki).mp xk,(b _ li).mp yl⟩⟩

theorem assemble (V : ZFCModel.{0}) (A : V.obj) {R : V.obj → V.obj → Prop} (d : Bin V R) :
    ∃ D, V.Map D A (V.power V.omega) ∧ ∀ t, V.mem t A → ∀ n, V.mem n V.omega →
      (V.mem n (V.ev D t) ↔ R t n) := by
  obtain ⟨H,h⟩ := V.defineRel A V.omega R d
  obtain ⟨D,m,u⟩ := V.func A (V.power V.omega) (payload V V.omega H)
    (payloadDF _ (DF.const _ _) (DF.input _))
    (fun _ _ => (V.laws.power_spec _ _).mpr fun _ v => ((payload_iff _ _ _ _ _).mp v).1)
  refine ⟨_,m,?_⟩
  intro t ht n hn
  rw [u _ ht,payload_iff,h.2 _ _ ht hn]
  exact and_iff_right hn

theorem sigma (F : V.obj) (z : V.Product (V.power V.omega) (V.power V.omega) Z) :
    ∃ D, V.Map D Z (V.power V.omega) ∧ Sigma V.toSets (V.power V.omega) Z D ∧
      ∀ x y, V.mem x (V.power V.omega) → V.mem y (V.power V.omega) →
        ∀ n, V.mem n V.omega → (V.mem n (val2 V D x y) ↔
          ∃ m, V.mem m V.omega ∧ ¬Window V F n m x y) := by
  let X := V.power V.omega
  obtain ⟨D,d,g⟩ := assemble V Z (R:=fun t n => ∃ m, V.mem m V.omega ∧
    ¬Window V F n m (π₀ V t) (π₁ V t)) (by cells1634)
  have key (x y) (hx : V.mem x X) (hy : V.mem y X) (n) (hn : V.mem n V.omega) :
      V.mem n (val2 V D x y) ↔ ∃ m, V.mem m V.omega ∧ ¬Window V F n m x y := by
    simpa only [π₀_pair,π₁_pair] using g _ (pair_of z hx hy) _ hn
  refine ⟨_,d,?_,key⟩
  intro n hn
  obtain ⟨R,r⟩ := V.defineRel V.omega Z
    (fun m t => ¬ Window V F n m (π₀ V t) (π₁ V t)) (by cells1634)
  obtain ⟨H,h,l⟩ := V.func V.omega (V.power Z) (payload V Z R)
    (payloadDF _ (DF.const _ _) (DF.input _))
    (fun _ _ => (V.laws.power_spec _ _).mpr fun _ v => ((payload_iff _ _ _ _ _).mp v).1)
  have b (m) (hm : V.mem m V.omega) (x y) (hx : V.mem x X) (hy : V.mem y X) :
      V.atPair (V.app H m) x y ↔ ¬Window V F n m x y := by
    have w := pair_of z hx hy
    unfold IU16410.Sets.atPair
    rw [←ev_map h hm,l _ hm,payload_iff,r.2 _ _ hm w,and_iff_right w]
    simp only [π₀_pair,π₁_pair]
  refine ⟨_,h,fun _ hm => closed (b _ hm),?_⟩
  intro x y hx hy
  rw [←ev_map d (pair_of z hx hy)]
  exact (key x y hx hy _ hn).trans
    (exists_congr fun _ => and_congr_right fun hm => (b _ hm _ _ hx hy).symm)

end System
end Glass
end
end IU1634.Native
