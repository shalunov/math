import DouchaSweepStateBox16410

/-! Actual internal good-stage relation on the constructed five-graph
box. It remembers every processed identity and every deeper value. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 44000000
set_option maxRecDepth 17000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def RawSweepGood (M : ZFCModel.{0})
    (B L R A mul uId omega z d e n top flags costs N space parent depth paths lo hi x y
      plan roster bId level initial stage state : M.obj) : Prop :=
  ∃ l r p q val, RawPackState M state l r p q val ∧
    RawSlimStepState M B L R A mul uId omega z d e n top flags costs N space parent depth paths lo hi x y l r p q val ∧
    RawDone M plan roster val bId stage ∧ RawDeeperKeeps M N depth level initial val

theorem dRawSweepGood (M : ZFCModel.{0})
    (B L R A mul uId omega z d e n top flags costs N space parent depth paths lo hi x y
      plan roster bId level initial stage state : Nat) :
    M.D (fun s => RawSweepGood M (s B) (s L) (s R) (s A) (s mul) (s uId) (s omega) (s z)
      (s d) (s e) (s n) (s top) (s flags) (s costs) (s N) (s space) (s parent) (s depth) (s paths)
      (s lo) (s hi) (s x) (s y) (s plan) (s roster) (s bId) (s level) (s initial) (s stage) (s state)) := by
  unfold RawSweepGood
  iterate 5 apply D.some
  exact (dRawPackState M (state+5) 4 3 2 1 0).both
    ((dRawSlimStepState M (B+5) (L+5) (R+5) (A+5) (mul+5) (uId+5) (omega+5) (z+5)
      (d+5) (e+5) (n+5) (top+5) (flags+5) (costs+5) (N+5) (space+5) (parent+5) (depth+5)
      (paths+5) (lo+5) (hi+5) (x+5) (y+5) 4 3 2 1 0).both
    ((dRawDone M (plan+5) (roster+5) 0 (bId+5) (stage+5)).both
    (dRawDeeperKeeps M (N+5) (depth+5) (level+5) (initial+5) 0)))

/-- Build the actual good relation on the concrete history domain.
Its semantic tests are separately checked, not postulated. -/
theorem sweep_good_graph (M : ZFCModel.{0}) (N Box count B L R A mul uId d e n flags costs
    space parent depth paths lo hi x y plan roster bId level initial : M.obj) :
    ∃ Good, M.Rel (M.succ count) Box Good (fun i s =>
      RawSweepGood M B L R A mul uId M.omega M.empty d e n (M.succ n) flags costs N space parent depth
        paths lo hi x y plan roster bId level initial i s) := by
  let params := push B (push L (push R (push A (push mul (push uId (push M.omega (push M.empty (push d (push e (push n (push (M.succ n) (push flags (push costs (push N (push space (push parent (push depth (push paths (push lo (push hi (push x (push y (push plan (push roster (push bId (push level (M.env initial)))))))))))))))))))))))))))
  obtain ⟨G,HG⟩ := M.relate (M.succ count) Box params (fun s =>
    RawSweepGood M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9)
      (s 10) (s 11) (s 12) (s 13) (s 14) (s 15) (s 16) (s 17) (s 18) (s 19)
      (s 20) (s 21) (s 22) (s 23) (s 24) (s 25) (s 26) (s 27) (s 28) (s 29) (s 0) (s 1))
    (dRawSweepGood M 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 0 1)
  exact ⟨G,HG⟩

/-- Encode the exact three endpoint equations on the unchanged node
map. The raw step can be read against the existing value graphs. -/
def RawSweepValueMove (M : ZFCModel.{0}) (N lo hi Bmul cut a inv old new : M.obj) : Prop :=
  ∀ t l h v v', M.mem t N → M.atPair lo t l → M.atPair hi t h →
    M.atPair old t v → M.atPair new t v' →
    ((h = cut ∧ l ≠ cut ∧ MulValues M Bmul v inv v') ∨
     (l = cut ∧ h ≠ cut ∧ MulValues M Bmul a v v') ∨
     (l ≠ cut ∧ h ≠ cut ∧ v' = v))

theorem dRawSweepValueMove (M : ZFCModel.{0}) (N lo hi Bmul cut a inv old new : Nat) :
    M.D (fun e => RawSweepValueMove M (e N) (e lo) (e hi) (e Bmul) (e cut)
      (e a) (e inv) (e old) (e new)) := by
  unfold RawSweepValueMove
  iterate 5 apply D.every
  apply D.imp (D.atom M 4 (N+5))
  apply D.imp (D.atPair M (lo+5) 4 3)
  apply D.imp (D.atPair M (hi+5) 4 2)
  apply D.imp (D.atPair M (old+5) 4 1)
  apply D.imp (D.atPair M (new+5) 4 0)
  exact (((D.equal M 2 (cut+5)).both ((D.equal M 3 (cut+5)).neg.both
    (dMulValues M (Bmul+5) 1 (inv+5) 0))).either
    (((D.equal M 3 (cut+5)).both ((D.equal M 2 (cut+5)).neg.both
      (dMulValues M (Bmul+5) (a+5) 1 0))).either
    ((D.equal M 3 (cut+5)).neg.both ((D.equal M 2 (cut+5)).neg.both (D.equal M 0 1)))))

theorem raw_sweep_value_move_of_readback (B : GroupCode M) {N lo hi top cut a old new : M.obj}
    (L : M.Map lo N top) (H : M.Map hi N top)
    (V : M.Map old N B.carrier) (V' : M.Map new N B.carrier)
    (aB : M.mem a B.carrier)
    (both : ∀ t, M.mem t N → M.app lo t = cut → M.app hi t ≠ cut)
    (read : NodeValueReadback M B N lo hi old cut a new) :
    RawSweepValueMove M N lo hi B.mul cut a (B.inverse a) old new := by
  classical
  intro t l h v v' tn tl th tv tv'
  rw [← map_at L tl,← map_at H th,← map_at V tv,← map_at V' tv']
  have vB := (V.2 _ tn).1
  by_cases left : M.app lo t = cut
  · have right := both t tn left
    exact .inr (.inl ⟨left,right,(mul_values_iff B aB vB).mpr (read.left t tn left).symm⟩)
  · by_cases right : M.app hi t = cut
    · exact .inl ⟨right,left,(mul_values_iff B vB (inverse_mem B aB)).mpr (read.right t tn right).symm⟩
    · exact .inr (.inr ⟨left,right,read.unchanged t tn left right⟩)

end IU16410.DouchaMixed

