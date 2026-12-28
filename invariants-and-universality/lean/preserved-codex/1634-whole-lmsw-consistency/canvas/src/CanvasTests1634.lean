import CanvasArea1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
namespace System
variable {g : System V}

def cell (V : ZFCModel.{0}) (s d z : V.obj) :=
  V.mem (π₀ V z) s ∧ V.mem (π₁ V z) d ∧ z = V.ordered (π₀ V z) (π₁ V z)

theorem cellDP (V : ZFCModel.{0}) : Internal3 V (cell V) := by
  intro X C s d z a b u
  have i := fieldDF V false u
  have j := fieldDF V true u
  exact (DP.mem i a).both ((DP.mem j b).both (DP.eq u (i.ordered j)))

theorem chart_mask {f h : V.obj → V.obj} (g : System V) (d : InternalFn V f)
    (t : InternalFn V h) (K : V.obj)
    (s : ∀ p, g.full.valid p → Region V (f p) K) :
    ∃ m : Mask V V.omega g.full.valid, ∀ p q, g.full.valid p → m.Fits p q →
      ∀ i x, V.mem i (f p) → V.mem i (f q) → V.mem x (vertices V p) → V.mem x (vertices V q) →
        (V.atPair (h p) i x ↔ V.atPair (h q) i x) := by
  obtain ⟨B,b⟩ := V.cartesian K V.omegaTwo
  obtain ⟨m,a⟩ := bit_mask (omegaInf V) g.full.valid B
    (fun p z => cell V (f p) (vertices V p) z)
    (fun i j => cellDP V (d i) (vtDF V i) j) (by
      intro p hp
      obtain ⟨D,u⟩ := V.cartesian (f p) (vertices V p)
      exact ⟨_,product_low u (omegaInf V) (s _ hp).2 hp.1.2.2.1.2,
        fun _ l => (u _).mpr ⟨_,_,l.1,l.2.1,l.2.2⟩⟩)
    (fun p z _ => V.mem z (h p)) (fun i j _ => DP.mem j (t i))
  refine ⟨m,?_⟩
  intro p q hp fit i x l r y z
  have v := (b (V.ordered i x)).mpr ⟨_,_,(s _ hp).1 _ l,hp.1.2.2.1.1 _ y,rfl⟩
  exact a _ _ fit _ v (by simp only [cell,π₀_pair,π₁_pair];exact ⟨l,y,trivial⟩)
    (by simp only [cell,π₀_pair,π₁_pair];exact ⟨r,z,trivial⟩) _ V.laws.infinity.1.1

structure Fit (g : System V) (p q : V.obj) : Prop where
  left : g.full.valid p
  right : g.full.valid q
  marks : ∀ i x, V.mem i (stages V p) → V.mem i (stages V q) →
    V.mem x (vertices V p) → V.mem x (vertices V q) →
    (V.atPair (ink V p) i x ↔ V.atPair (ink V q) i x)
  edges : ∀ x y, V.mem x (vertices V p) → V.mem x (vertices V q) →
    V.mem y (vertices V p) → V.mem y (vertices V q) →
    (V.atPair (bits V p) x y ↔ V.atPair (bits V q) x y)
  same : ∀ x, V.mem x V.omegaTwo → g.area p x → g.area q x →
    (V.mem x (vertices V p) ↔ V.mem x (vertices V q))

theorem Fit.swap (w : g.Fit p q) : g.Fit q p :=
  ⟨w.right,w.left,fun _ _ i j a b => (w.marks _ _ j i b a).symm,
    fun _ _ i j a b => (w.edges _ _ j i b a).symm,fun _ i a b => (w.same _ i b a).symm⟩

theorem test_mask (g : System V) : ∃ m : Mask V V.omega g.full.valid,
    ∀ p q, g.full.valid p → g.full.valid q → m.Fits p q → g.Fit p q := by
  obtain ⟨m,u⟩ := g.area_mask
  obtain ⟨a,v⟩ := g.chart_mask (stDF V) (inkDF V) g.T (fun _ h => h.1.2.1)
  obtain ⟨b,f⟩ := g.chart_mask (vtDF V) (bitsDF V) V.omegaTwo (fun _ h => h.1.2.2.1)
  obtain ⟨c,l⟩ := Mask.together (omegaInf V) a b
  obtain ⟨d,r⟩ := Mask.together (omegaInf V) m c
  refine ⟨d,?_⟩
  intro p q hp hq e
  obtain ⟨k,y⟩ := r _ _ e
  exact ⟨hp,hq,v _ _ hp (l _ _ y).1,f _ _ hp (l _ _ y).2,u _ _ k⟩
end System
end Canvas
end
end IU1634.Native
