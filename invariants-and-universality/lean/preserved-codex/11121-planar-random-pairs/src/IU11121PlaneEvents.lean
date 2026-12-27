import IU11121PairTests
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

def Rectangle (V : ZFCModel.{0}) (d a : V.obj) :=
  ∃ r s, V.mem r d ∧ V.mem s d ∧ ProdSet V.toSets r s a

theorem plane_events (sg : Sigma V.toSets i d) :
    ∃ t u, Product V.toSets i d i d t u := by
  obtain ⟨t,pr⟩ := V.cartesian i i
  obtain ⟨b,h⟩ := V.cut (V.power t) (push t (push V.omega (V.env d))) (fun z =>
    ∀ c, Closed V (z 1) (z 2) c → (∀ a, Rectangle V (z 3) a → V.mem a c) → V.mem (z 0) c)
    (by unfold Rectangle ProdSet Closed Diff CodedUnion; sets16410)
  have read (a) : V.mem a b ↔ V.sub a t ∧ ∀ c, Sigma V.toSets t c →
      (∀ a, Rectangle V d a → V.mem a c) → V.mem a c :=
    (h a).trans (and_congr (V.laws.power_spec _ _) (forall_congr' fun _ =>
      imp_congr_left (closed_iff (V := V))))
  refine ⟨t,b,pr,⟨fun _ m => (V.laws.power_spec _ _).mpr ((read _).mp m).1,
    (read _).mpr ⟨fun _ m => m,fun _ sig _ => sig.2.1⟩,?_,?_⟩,?_,
    fun c s rays a ha => ((read _).mp ha).2 c s rays⟩
  · intro a w v ha hw df
    obtain ⟨ai,p⟩ := (read _).mp ha
    exact (read _).mpr ⟨fun _ m => ai _ ((df _).mp m).1,fun c s rays =>
      s.2.2.1 _ _ _ (p c s rays) (((read _).mp hw).2 c s rays) df⟩
  · intro u a mu un
    refine (read a).mpr ⟨?_,fun c s rays => s.2.2.2 u a
      ⟨mu.1,fun i hi => ⟨((read _).mp (mu.2 i hi).1).2 c s rays,(mu.2 _ hi).2⟩⟩ un⟩
    intro z hz
    obtain ⟨n,hn,m⟩ := (un _).mp hz
    exact ((read _).mp (mu.2 _ hn).1).1 _ m
  rintro a ⟨r,s,hr,hs,prod⟩
  refine (read _).mpr ⟨?_,fun _ _ all => all a ⟨r,s,hr,hs,prod⟩⟩
  intro z hz
  obtain ⟨u,v,ur,vs,e⟩ := (prod _).mp hz
  exact (pr _).mpr ⟨u,v,(V.laws.power_spec _ _).mp (sg.1 _ hr) _ ur,
    (V.laws.power_spec _ _).mp (sg.1 _ hs) _ vs,e⟩

theorem prod_mem (pr : ProdSet V.toSets a d t) :
    V.mem (V.ordered r s) t ↔ V.mem r a ∧ V.mem s d := by
  constructor
  · intro m
    obtain ⟨u,v,hu,hv,eq⟩ := (pr _).mp m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact ⟨hu,hv⟩
  exact fun m => (pr _).mpr ⟨_,_,m.1,m.2,rfl⟩

theorem plane_distribution (P : Data V j x b c f g) (prod : Product V.toSets i d i d t u)
    (mp : V.Map p x y) (pre : ∀ a, Rectangle V d a → Readable V x b p a)
    (full : ∃ s, V.mem s b ∧ V.app g s = V.app g x ∧ Pre V.toSets x p t s) :
    ∃ μ, Distribution V x b g p t u μ := by
  obtain ⟨v,hv⟩ := V.cut u (push b (push x (V.env p)))
    (fun z => ∃ t, V.mem t (z 1) ∧ Pull V (z 2) (z 3) (z 0) t) (by unfold Pull; sets16410)
  have code (a) : V.mem a v ↔ V.mem a u ∧ Readable V x b p a :=
    (hv _).trans (and_congr_right fun _ => exists_congr fun _ =>
      and_congr_right fun _ => pull_iff (V := V) mp)
  obtain ⟨s,hs,eq,ps⟩ := full
  have sub : V.sub u v := by
    apply prod.2.2.2 v
    · exact read_sigma P.alg.2.1 prod.2.1 mp ⟨s,hs,ps⟩ code
    exact fun a h => (code a).mpr ⟨prod.2.2.1 _ h,pre _ h⟩
  exact distribute P prod.2.1 mp (fun _ h => ((code _).mp (sub _ h)).2) ps eq

theorem Data.full_inter (P : Data V j x b c f g) (ha : V.mem a b) (hd : V.mem d b)
    (ad : V.app g d = V.app g x) (meet : Intersection V.toSets a d t) :
    V.app g t = V.app g a := by
  have ht := P.cap ha hd meet
  refine sub_eq (V := V) (P.mono ht ha (fun z m => ((meet z).mp m).1)) ?_
  apply reflect_sub (P.cut ha) (P.cut ht) (1+allowance V)
  intro m hm
  obtain ⟨s,ds⟩ := difference V.laws x d
  have hs := P.diff P.alg.2.1.2.1 hd ds
  have le := (P.partition_cost P.alg.2.1.2.1 hd (P.sub hd) ds hm).1
  have eq : cost V g d m = cost V g x m := by unfold cost; rw [ad]
  have low := P.cover_cost ht hs ha (fun r h => by
    rw [meet,ds]; have rx := P.sub ha _ h; tauto) hm
  change cost V g a m ≤ cost V g t m + _
  grind only

end
end IU11121.ProductSpace
