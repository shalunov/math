import CanvasFusion1634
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

theorem trim (g : System V) (h : g.full.valid p) {r : V.obj} (hr : V.isTrans r) :
    ∃ q, (g.cut r).valid q ∧ Strong V p q ∧
      ∀ t, Strong V p t → V.sub (vertices V t) r → Strong V q t := by
  obtain ⟨D,d⟩ := V.defineSet (vertices V p) (fun y => V.mem y r) (by slots1634)
  obtain ⟨P,u⟩ := V.defineSet (ink V p) (fun t => V.mem (π₁ V t) r)
    (DP.mem (fieldDF V true (DF.input _)) (DF.const _ _))
  obtain ⟨E,e⟩ := V.defineSet (bits V p) (fun t => V.mem (π₀ V t) r ∧ V.mem (π₁ V t) r)
    ((DP.mem (fieldDF V false (DF.input _)) (DF.const _ _)).both
      (DP.mem (fieldDF V true (DF.input _)) (DF.const _ _)))
  let q := tile V (stages V p) D P E
  have l : stages V q = stages V p := by simp only [q,tile,stages,π₀_pair]
  have a : vertices V q = D := by simp only [q,tile,vertices,π₀_pair,π₁_pair]
  have b : ink V q = P := by simp only [q,tile,ink,π₀_pair,π₁_pair]
  have c : bits V q = E := by simp only [q,tile,bits,π₁_pair]
  rw [←a] at d
  rw [←b] at u
  rw [←c] at e
  have sd : V.sub (vertices V q) (vertices V p) := fun _ m => ((d _).mp m).1
  have w : Strong V p q := by
    refine ⟨by rw [l];exact fun _ t => t,sd,?_,?_⟩
    · intro i y _ m
      unfold IU16410.Sets.atPair
      rw [u,π₁_pair,and_iff_left ((d _).mp m).2]
    intro x y hx hy
    unfold IU16410.Sets.atPair
    rw [e,π₀_pair,π₁_pair,and_iff_left (And.intro ((d _).mp hx).2 ((d _).mp hy).2)]
  have t (z) (j : Strong V p z) (s : V.sub (vertices V z) r) : Strong V q z := by
    have k : V.sub (stages V z) (stages V q) := by rw [l]; exact j.1
    have o : V.sub (vertices V z) (vertices V q) := fun _ m => (d _).mpr ⟨j.2.1 _ m,s _ m⟩
    exact ⟨k,o,fun _ _ i m => (w.2.2.1 _ _ (k _ i) (o _ m)).symm.trans (j.2.2.1 _ _ i m),
      fun _ _ i m => (w.2.2.2 _ _ (o _ i) (o _ m)).symm.trans (j.2.2.2 _ _ i m)⟩
  have z : Raw V g.T g.R q := by
    refine ⟨by rw [l,a,b,c],by rw [l];exact h.1.2.1,
      ⟨fun _ m => h.1.2.2.1.1 _ (sd _ m),IU16410.ZFCModel.trans (sub_bound sd) h.1.2.2.1.2⟩,
      ?_,fun _ m => h.1.2.2.2.2.1 _ ((u _).mp m).1,?_⟩
    · intro x hx
      obtain ⟨j,m⟩ := (u _).mp hx
      obtain ⟨i,y,k,f,rfl⟩ := h.1.2.2.2.1 _ j
      rw [π₁_pair] at m
      exact ⟨_,_,by rw [l];exact k,(d _).mpr ⟨f,m⟩,rfl⟩
    intro x hx
    obtain ⟨j,m⟩ := (e _).mp hx
    obtain ⟨i,y,k,f,rfl⟩ := h.1.2.2.2.2.2 _ j
    rw [π₀_pair,π₁_pair] at m
    exact ⟨_,_,(d _).mpr ⟨k,m.1⟩,(d _).mpr ⟨f,m.2⟩,rfl⟩
  refine ⟨q,⟨z,fun _ m => ((d _).mp m).2,?_⟩,w,t⟩
  intro j _ i y o m n
  have jv := (z.pt m).2
  have yv := (z.pt n).2
  have hj := z.2.2.1.1 _ jv
  have jr := ((d _).mp jv).2
  have jr' : V.sub j r := hr _ jr
  have pull {x y} (hx : V.mem x (vertices V q)) (hy : V.mem y (vertices V q))
      (k : g.law g.H j i x y p) : g.law g.H j i x y q := by
    obtain ⟨s,hs,l,b⟩ := k
    have ss := ((g.earlier_iff hj).mp hs).2.1
    refine ⟨s,hs,t _ l (fun _ r => jr' _ (ss _ r)),?_⟩
    rwa [←w.2.2.2 _ _ hx hy]
  have k := h.2.2 _ hj _ _ o (w.marked z m) (w.marked z n)
  exact ⟨pull jv yv k.1,pull yv jv k.2⟩
end System
end Canvas
end
end IU1634.Native
