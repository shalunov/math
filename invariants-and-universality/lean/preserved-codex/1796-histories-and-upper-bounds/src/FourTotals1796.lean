import FiniteSubsetInduction1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f Z Y W H x y z w : M.obj}

def Four (M : ZFCModel.{0}) (R : M.obj) (P : M.obj → M.obj → M.obj → M.obj → Prop) :=
  ∃ k, ∀ x y z w, M.mem x R → M.mem y R → M.mem z R → M.mem w R →
    (M.atPair k (M.ordered x y) (M.ordered z w) ↔ P x y z w)

theorem four_totals {P : M.obj → M.obj → M.obj → M.obj → Prop}
    (a : RealOp M Q R f Radius.sum) (c : CutLine M Q R)
    (hx : FiniteMoment M Q R f Z X x) (hy : FiniteMoment M Q R f Z Y y)
    (hz : FiniteMoment M Q R f Z W z) (hw : FiniteMoment M Q R f Z H w)
    (code : Four M R P) (zero : P Q Q Q Q)
    (add : ∀ l m n r s t u v, M.mem l R → M.mem m R → M.mem n R → M.mem r R →
      M.mem s R → M.mem t R → M.mem u R → M.mem v R → P l m n r → P s t u v →
      P (joinVal M f l s) (joinVal M f m t) (joinVal M f n u) (joinVal M f r v))
    (test : ∀ i, M.mem i Z → P (M.app X i) (M.app Y i) (M.app W i) (M.app H i)) :
    P x y z w := by
  obtain ⟨a1,l1,z1,s1,b1,j1,k1,c1⟩ := hx.contributions a c
  obtain ⟨a2,l2,z2,s2,b2,j2,k2,c2⟩ := hy.contributions a c
  obtain ⟨a3,l3,z3,s3,b3,j3,k3,c3⟩ := hz.contributions a c
  obtain ⟨a4,l4,z4,s4,b4,j4,k4,c4⟩ := hw.contributions a c
  obtain ⟨_,d1,f1,g1,g2⟩ := finite_inside j1 j2 k1 k2
  obtain ⟨_,d2,f2,g3,g4⟩ := finite_inside j3 j4 k3 k4
  obtain ⟨S,sub,fin,v1,v2⟩ := finite_inside d1 d2 f1 f2
  obtain ⟨k,p⟩ := code
  obtain ⟨D,mem⟩ := M.cut (M.power Z) (push a1 (push a2 (push a3 (push a4 (M.env k)))))
    (fun s => ∃ r t u v α β, M.atPair (s 1) (s 0) r ∧ M.atPair (s 2) (s 0) t ∧
      M.atPair (s 3) (s 0) u ∧ M.atPair (s 4) (s 0) v ∧ α = M.ordered r t ∧
      β = M.ordered u v ∧ M.atPair (s 5) α β) (by sets16410)
  let good A := P (M.app a1 A) (M.app a2 A) (M.app a3 A) (M.app a4 A)
  have read (A) (h : M.sub A Z) : M.mem A D ↔ good A := by
    have m := (M.laws.power_spec _ _).mpr h
    have u1 := l1.2 _ m
    have u2 := l2.2 _ m
    have u3 := l3.2 _ m
    have u4 := l4.2 _ m
    unfold good
    rw [mem,and_iff_right m,← p _ _ _ _ u1.1 u2.1 u3.1 u4.1]
    constructor
    · rintro ⟨r,t,u,v,_,_,r1,r2,r3,r4,rfl,rfl,e⟩
      change M.atPair a1 A r at r1
      change M.atPair a2 A t at r2
      change M.atPair a3 A u at r3
      change M.atPair a4 A v at r4
      rw [map_at l1 r1,map_at l2 r2,map_at l3 r3,map_at l4 r4]
      exact e
    exact fun e => ⟨_,_,_,_,_,_,u1.2,u2.2,u3.2,u4.2,rfl,rfl,e⟩
  have ok : good S := by
    refine finite_subset_induction sub fin read ?_ ?_
    · unfold good
      rw [z1,z2,z3,z4]
      exact zero
    intro A i ss hi no old
    have m := (M.laws.power_spec _ _).mpr ss
    unfold good
    rw [s1 _ _ ss hi no,s2 _ _ ss hi no,s3 _ _ ss hi no,s4 _ _ ss hi no]
    exact add _ _ _ _ _ _ _ _ (l1.2 _ m).1 (l2.2 _ m).1 (l3.2 _ m).1 (l4.2 _ m).1
      (hx.1.2 _ hi).1 (hy.1.2 _ hi).1 (hz.1.2 _ hi).1 (hw.1.2 _ hi).1 old (test _ hi)
  unfold good at ok
  rw [c1 _ sub (fun _ j => v1 _ (g1 _ j)),c2 _ sub (fun _ j => v1 _ (g2 _ j)),
    c3 _ sub (fun _ j => v2 _ (g3 _ j)),c4 _ sub (fun _ j => v2 _ (g4 _ j))] at ok
  exact ok

end IU1796.History
