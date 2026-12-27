import IU11121ViewGeneric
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

variable {W : ZFCModel.{0}} (R : RandomOver V W k) (G : Data V R.bits R.space R.events c f R.ν)
open IU16410.ZFCModel

theorem infinite_omega (V : ZFCModel.{0}) : ¬ FiniteSet V V.omega := by
  rintro ⟨n,hn,e⟩
  exact smaller V.omega_card hn (small_of_equinum e)

def Bundle (V : ZFCModel.{0}) (s i j H : V.obj) :=
  (∃ r, V.Map H s r) ∧ (∀ n, V.mem n s → V.Map (V.app H n) i j ∧ V.InjOn (V.app H n) i) ∧
    ∀ n m z w, V.mem n s → V.mem m s → V.mem z i → V.mem w i →
      V.app (V.app H n) z = V.app (V.app H m) w → n = m

theorem Bundle.free (bu : Bundle V s i j l) (big : ¬ FiniteSet V s) (fin : FiniteSubset V.toSets u j) :
    ∃ n, V.mem n s ∧ Away V (V.app l n) i u := by
  obtain ⟨⟨_,ml⟩,all,uniq⟩ := bu
  by_contra no
  obtain ⟨T,hT⟩ := V.relate s u (V.env l)
    (fun z => ∃ h a, V.atPair (z 2) (z 0) h ∧ V.atPair h a (z 1)) (by sets16410)
  apply big
  apply finite_of_bound (V := V) _ fin.2
  apply disjoint_codes hT
  · intro n hn
    by_contra none
    exact no ⟨n,hn,fun a ha hz => none ⟨_,hz,_,a,(ml.2 _ hn).2,((all _ hn).1.2 _ ha).2⟩⟩
  rintro n m y hn hm _ ⟨h,z,nh,zh⟩ ⟨q,w,mq,wq⟩
  change V.atPair l n h at nh
  change V.atPair l m q at mq
  rw [← map_at ml nh] at zh
  rw [← map_at ml mq] at wq
  have a := (all _ hn).1
  have b := (all _ hm).1
  exact uniq n m z w hn hm (pair_domain a zh).1 (pair_domain b wq).1
    ((map_at a zh).trans (map_at b wq).symm)

include G Q in
theorem bundle_hits (hd : Positive V.toSets b' g' d) (bu : Bundle V s i R.bits l)
    (big : ¬ FiniteSet V s) : ∃ n, V.mem n s ∧ ReadsEvent R i (V.app l n) d := by
  obtain ⟨r,ml⟩ := bu.1
  obtain ⟨t,ht⟩ := V.cut r (push l (V.env s))
    (fun b => ∃ n, V.mem n (b 2) ∧ V.atPair (b 1) n (b 0)) (by sets16410)
  have spec (h) : V.mem h t ↔ ∃ n, V.mem n s ∧ V.app l n = h := by
    refine ⟨fun z => ?_,?_⟩
    · obtain ⟨_,n,hn,e⟩ := (ht h).mp z
      exact ⟨n,hn,map_at ml e⟩
    rintro ⟨n,hn,rfl⟩
    exact (ht _).mpr ⟨(ml.2 _ hn).1,n,hn,(ml.2 _ hn).2⟩
  obtain ⟨h,mh,hit⟩ := block_hits (m := t) Q R G hd (by
    intro h hm
    obtain ⟨n,hn,rfl⟩ := (spec _).mp hm
    exact bu.2.1 _ hn) (by
    intro u fin
    obtain ⟨n,hn,away⟩ := bu.free big fin
    exact ⟨_,(spec _).mpr ⟨n,hn,rfl⟩,away⟩)
  obtain ⟨n,hn,rfl⟩ := (spec _).mp mh
  exact ⟨n,hn,hit⟩

def Col (V : ZFCModel.{0}) (h i f a : V.obj) :=
  ∀ z, V.mem z i → V.app h z = V.ordered a (V.app f z)

theorem columns (pr : ProdSet V.toSets k V.omega j)
    (sk : V.sub s k) (mf : V.Map f i V.omega) (inj : V.InjOn f i) :
    ∃ H, Bundle V s i j H ∧ ∀ a, V.mem a s → Col V (V.app H a) i f a := by
  obtain ⟨Y,sy⟩ := V.map_space i j
  obtain ⟨T,hT⟩ := V.relate s Y (push i (V.env f)) (fun z =>
    ∀ w, V.mem w (z 2) → ∃ l y, V.atPair (z 3) w l ∧ y = V.ordered (z 0) l ∧ V.atPair (z 1) w y)
    (by sets16410)
  obtain ⟨H,mH,sel⟩ := select hT (by
    intro a ha
    obtain ⟨S,hS⟩ := V.relate i j (push f (V.env a))
      (fun z => ∃ l, V.atPair (z 2) (z 0) l ∧ z 1 = V.ordered (z 3) l) (by sets16410)
    obtain ⟨h,mh,spec⟩ := select hS (fun z hz =>
      ⟨_,(pr _).mpr ⟨_,_,sk _ ha,(mf.2 _ hz).1,rfl⟩,_,(mf.2 _ hz).2,rfl⟩)
    refine ⟨h,(sy _).mpr mh,fun z hz => ?_⟩
    obtain ⟨l,eq,ey⟩ := spec z hz
    exact ⟨l,_,eq,ey,(mh.2 _ hz).2⟩)
  have read (a) (ha : V.mem a s) : Col V (V.app H a) i f a := by
    intro z hz
    obtain ⟨l,y,eq,ey,ed⟩ := sel _ ha z hz
    exact (map_at ((sy _).mp (mH.2 _ ha).1) ed).trans
      (ey.trans (congrArg (V.ordered a) (map_at mf eq).symm))
  refine ⟨H,⟨⟨_,mH⟩,fun a ha => ⟨(sy _).mp (mH.2 _ ha).1,?_⟩,?_⟩,read⟩
  · intro z w hz hw e
    rw [read _ ha z hz,read _ ha w hw] at e
    exact inj _ _ hz hw (ordered_inj (M := V) e).2
  intro a d z w ha hd hz hw e
  rw [read _ ha z hz,read _ hd w hw] at e
  exact (ordered_inj (M := V) e).1

end
end IU11121.ProductSpace
