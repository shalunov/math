import GuestApprox16410
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
set_option maxRecDepth 15000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {G H : GroupCode M}
variable {Q d e u v w x y z : M.obj}

variable {T U C : GroupCode M} {E f L t A a : M.obj}

def RawFast (M : ZFCModel.{0}) (o z T Q d E f x u : M.obj) : Prop :=
  ∃ a, M.Map a Q T ∧ ∀ i j, IsRadius M o z i j →
    ∃ l y v, MulValues M a i j l ∧ M.atPair E l y ∧ M.atPair f l v ∧ MulValues M u i j v ∧
      CutTest M d x y i j

theorem dRawFast (M : ZFCModel.{0}) (o z T Q d E f x u : Nat) :
    M.D (fun s => RawFast M (s o) (s z) (s T) (s Q) (s d) (s E) (s f) (s x) (s u)) := by
  unfold RawFast
  repeat first | apply dMulValues | apply dIsRadius | apply dCutTest | apply D.graph |
    apply D.atPair | apply D.every | apply D.imp | apply D.both | apply D.some

theorem raw_fast_iff (B : DensePair G T U d e E f) (N : NetMetric U C e Q L)
    (hu : M.mem u C.carrier) :
    RawFast M M.omega M.empty T.carrier Q d E f x u ↔ FastLift T Q d E f x u := by
  have m := ((N.read _).mp hu).1
  constructor
  · rintro ⟨a,h,g⟩
    refine ⟨a,h,fun q => ?_⟩
    obtain ⟨l,y,v,a',y',v',z,c⟩ := g _ _ (radius_valid q)
    have al := (val_test N.codes h q).mp a'
    rw [al,map_at B.left.1 y',map_at B.right.1 v']
    exact ⟨(val_test N.codes m q).mp z,(cut_test_iff q _ _ _).mp c⟩
  rintro ⟨a,h,g⟩
  refine ⟨a,h,fun _ _ w => ?_⟩
  let q := actual_radius w
  have b : M.mem (atR a q) T.carrier := (h.2 _ (rc_mem N.codes q)).1
  exact ⟨_,_,_,(val_test N.codes h q).mpr rfl,(B.left.1.2 _ b).2,(B.right.1.2 _ b).2,
    (val_test N.codes m q).mpr (g q).1,(cut_test_iff q _ _ _).mpr (g q).2⟩

theorem choose_nets (B : DensePair G T U d e E f) (N : NetMetric U C e Q L)
    (D : MetricCuts G d) :
    ∃ g, M.Map g G.carrier C.carrier ∧
      ∀ x, M.mem x G.carrier → Represents T Q d E f x (M.app g x) := by
  obtain ⟨r,R⟩ := M.relate G.carrier C.carrier (push M.omega (push M.empty (push T.carrier
    (push Q (push d (push E (M.env f)))))))
    (fun s => RawFast M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) (s 1))
    (dRawFast M 5 6 7 8 9 10 11 0 1)
  change M.Rel G.carrier C.carrier r (fun x u => RawFast M M.omega M.empty T.carrier Q d E f x u) at R
  obtain ⟨g,p,h⟩ := select R (fun x hx => by
    obtain ⟨u,m,k⟩ := fast_exists B N D hx
    exact ⟨u,m,(raw_fast_iff B N m).mpr k⟩)
  exact ⟨g,p,fun _ hx => fast_represent B N.codes D hx ((raw_fast_iff B N (p.2 _ hx).1).mp (h _ hx))⟩

end IU16410.DouchaMixed
