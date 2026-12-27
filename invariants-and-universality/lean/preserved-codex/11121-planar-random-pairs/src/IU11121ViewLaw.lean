import IU11121CrossMass
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

variable {b' c' f' g' : V.obj}
variable (P : Data V j x b c f g) (Q : Data V i y b' c' f' g') (L' : Lens V j x i y h p)

include P in
theorem Data.partition_cost (ha : V.mem a b) (hd : V.mem d b)
    (sub : V.sub d a) (df : Diff V.toSets a d t) (hm : 0 < M) :
    cost V g d M + cost V g t M ≤ cost V g a M + 1 ∧
    cost V g a M ≤ cost V g d M + cost V g t M + 2 := by
  have ht := P.diff ha hd df
  apply sum_grid (P.cut hd) (P.cut ht) (P.cut ha) _ hm
  apply P.additive hd ht (fun z h k => ((df _).mp k).2 h)
  intro z
  rw [df]
  exact ⟨fun h => or_iff_not_imp_left.mpr fun k => ⟨h,k⟩,fun h => h.elim (sub z) And.left⟩

include P Q L'
theorem Lens.pre_le (hd : V.mem d b') (ht : V.mem t b) (pre : Pre V.toSets x p d t) :
    V.sub (V.app g t) (V.app g' d) := by
  intro z hz
  obtain ⟨pos,r,pr,lt,high⟩ := (P.ext.2 _ ht z).mp hz
  refine (Q.ext.2 _ hd z).mpr ⟨pos,r,pr,lt,?_⟩
  rintro a ⟨ma,inc,cov⟩
  obtain ⟨q,mq,sel⟩ := gather (V := V) (c := c) L'.mp ma (by
    intro n hn
    obtain ⟨e,pe⟩ := project_event (V := V) L'.mp (V.app a n)
    exact ⟨e,(L'.field_exact P Q (ma.2 _ hn).1 pe).1,pe⟩)
  have co : Covers V c t q := by
    refine ⟨mq,?_,?_⟩
    · intro n hn l ml
      obtain ⟨lx,m⟩ := (sel n hn l).mp ml
      exact (sel _ (V.laws.infinity.1.2 n hn) l).mpr ⟨lx,inc n hn _ m⟩
    intro l ml
    obtain ⟨lx,md⟩ := (pre l).mp ml
    obtain ⟨n,hn,e⟩ := cov _ md
    exact ⟨n,hn,(sel n hn l).mpr ⟨lx,e⟩⟩
  obtain ⟨n,hn,e⟩ := high q co
  have cn := (ma.2 _ hn).1
  have h := (L'.field_exact P Q cn (sel n hn)).2
  rw [P.same (mq.2 _ hn).1,Q.same cn] at h
  exact ⟨n,hn,h ▸ e⟩

theorem Lens.law (hd : V.mem d b') (pre : Pre V.toSets x p d t) :
    V.mem t b ∧ V.app g t = V.app g' d := by
  obtain ⟨t',ht,pe⟩ := (L'.meas P Q).2 _ hd
  have same : t' = t := V.laws.ext _ _ fun z => (pe _).trans (pre _).symm
  subst t'
  obtain ⟨w,dw⟩ := difference V.laws y d
  obtain ⟨u,du⟩ := difference V.laws x t
  have hy := Q.alg.2.1.2.1
  have hx := P.alg.2.1.2.1
  have hu := P.diff hx ht du
  have hw := Q.diff hy hd dw
  have ps : Pre V.toSets x p w u := by
    intro z
    rw [du,pre,dw]
    exact ⟨fun h => ⟨h.1,(L'.mp.2 _ h.1).1,fun k => h.2 ⟨h.1,k⟩⟩,fun h => ⟨h.1,fun k => h.2.2 k.2⟩⟩
  refine ⟨ht,sub_eq (V := V) (L'.pre_le P Q hd ht pre) ?_⟩
  have full := V.laws.ext _ _ (fun z => (P.full z).trans (Q.full z).symm)
  apply reflect_sub (Q.cut hd) (P.cut ht) (2+1)
  intro m hm
  have le := idx_mono (P.cut hu) (Q.cut hw) hm (L'.pre_le P Q hw hu ps)
  have hi := (Q.partition_cost hy hd (Q.sub hd) dw hm).1
  have lo := (P.partition_cost hx ht (P.sub ht) du hm).2
  change cost V g u m ≤ cost V g' w m at le
  change cost V g' d m ≤ cost V g t m + _
  have fl : cost V g x m = cost V g' y m := by unfold cost; rw [full]
  grind only

end
end IU11121.ProductSpace
