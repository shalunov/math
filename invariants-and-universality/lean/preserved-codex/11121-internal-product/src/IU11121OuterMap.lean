import IU11121Covers
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}

def ExtensionMap (V : ZFCModel.{0}) (b c f g : V.obj) :=
  (∃ t, V.Map g b t) ∧ ∀ a, V.mem a b → Outer V c f a (V.app g a)

theorem outer_map (b : V.obj) (mf : V.Map f c t) : ∃ g, ExtensionMap V b c f g := by
  obtain ⟨p,hp⟩ := V.cartesian V.omega V.omega
  obtain ⟨r,hr⟩ := V.relate b (V.power p) (push c (V.env f))
    (fun z => RawOuter V (z 2) (z 3) (z 0) (z 1)) (dRawOuter V 5 6 0 1)
  obtain ⟨g,m,sel⟩ := select hr (by
    intro a _
    obtain ⟨e,h⟩ := V.cut p (push c (push f (V.env a))) (fun z =>
      PosRat V.toSets (z 0) ∧ ∃ r, PosRat V.toSets r ∧ RatLT V.toSets (z 0) r ∧
      Strong V (z 1) (z 2) (z 3) r) (by
        repeat' first | apply dStrong | apply dRat | apply dLt | apply D.both | apply D.some)
    refine ⟨e,(V.laws.power_spec _ _).mpr fun q hq => ((h q).mp hq).1,fun q => ?_⟩
    apply (h q).trans
    apply and_iff_right_of_imp
    rintro ⟨⟨i,k,⟨hi,hk,_,eq⟩,_⟩,_⟩
    exact (hp q).mpr ⟨_,_,hi,hk,eq⟩)
  exact ⟨g,⟨_,m⟩,fun a ha => (raw_outer_iff (V := V) mf).mp (sel _ ha)⟩

theorem outer_mono (h : Outer V c f a x) (l : Outer V c f d y) (sub : V.sub a d) :
    V.sub x y := by
  intro q hq
  obtain ⟨p,r,pr,g,b⟩ := (h _).mp hq
  exact (l _).mpr ⟨p,r,pr,g,fun t k => b t ⟨k.1,k.2.1,fun z za => k.2.2 z (sub _ za)⟩⟩

theorem rate_trans (p : PosRat V.toSets q) (p' : PosRat V.toSets r) (p'' : PosRat V.toSets t)
    (l : RatLT V.toSets q r) (k : RatLT V.toSets r t) : RatLT V.toSets q t := by
  obtain ⟨a,b,_,bp,rfl⟩ := read_pos p
  obtain ⟨d,e,_,ep,rfl⟩ := read_pos p'
  obtain ⟨g,h,_,hp,rfl⟩ := read_pos p''
  exact (frac_lt bp hp).mpr (cross_trans ep ((frac_lt bp ep).mp l) ((frac_lt ep hp).mp k))

theorem rate_between (p : PosRat V.toSets q) (p' : PosRat V.toSets r)
    (l : RatLT V.toSets q r) :
    ∃ t, PosRat V.toSets t ∧ RatLT V.toSets q t ∧ RatLT V.toSets t r := by
  obtain ⟨a,b,ap,bp,rfl⟩ := read_pos p
  obtain ⟨d,e,dp,ep,rfl⟩ := read_pos p'
  have m := between_frac ((frac_lt bp ep).mp l)
  have h := add_pos bp ep
  exact ⟨_,positive (add_pos ap dp) h,(frac_lt bp h).mpr m.1,(frac_lt h ep).mpr m.2⟩

theorem under (l : Ledger V j x c f) (out : Outer V c f a t)
    (p' : Covers V c a p) (m : V.mem q t) : Exceeds V f p q := by
  obtain ⟨pq,r,_,lt,ab⟩ := (out _).mp m
  obtain ⟨n,hn,h⟩ := ab p p'
  exact ⟨n,hn,(score_cut (l.2.2 _ (p'.1.2 _ hn).1)).2.2 q r pq h lt⟩

theorem constant_cover (h : V.mem a c) (sub : V.sub d a) :
    ∃ p, Covers V c d p ∧ ∀ n, V.mem n V.omega → V.app p n = a := by
  obtain ⟨r,hr⟩ := V.relate V.omega c (V.env a) (fun z => z 1 = z 2) (by int16410)
  obtain ⟨p,m,sel⟩ := select hr (fun _ _ => ⟨a,h,rfl⟩)
  have eq : ∀ n, V.mem n V.omega → V.app p n = a := sel
  refine ⟨p,⟨m,?_,?_⟩,eq⟩
  · intro n hn
    rw [eq _ hn,eq _ (V.laws.infinity.1.2 _ hn)]
    exact fun _ k => k
  · intro z hz
    exact ⟨_,V.laws.infinity.1.1,by rw [eq _ V.laws.infinity.1.1]; exact sub _ hz⟩

theorem outer_bound (l : Ledger V j x c f) (out : Outer V c f a t) (hd : V.mem d c) (sub : V.sub a d) :
    V.sub t (V.app f d) := by
  obtain ⟨p,cov,eq⟩ := constant_cover (V := V) hd sub
  intro q m
  obtain ⟨n,hn,h⟩ := under l out cov m
  rwa [eq _ hn] at h

theorem outer_cut (l : Ledger V j x c f) (out : Outer V c f a t) (sub : V.sub a x) :
    Cut V.toSets t := by
  have hx := (l.1 _).mpr (local_full V j x)
  obtain ⟨b,pb,bx⟩ := (score_cut (l.2.2 _ hx)).1
  refine ⟨⟨b,pb,fun h => bx (outer_bound l out hx sub b h)⟩,?_,?_⟩
  · intro q m
    obtain ⟨pq,r,pr,lt,ab⟩ := (out _).mp m
    obtain ⟨s,ps,qs,sr⟩ := rate_between pq pr lt
    exact ⟨pq,s,(out _).mpr ⟨ps,r,pr,sr,ab⟩,qs⟩
  · intro q r pq m lt
    obtain ⟨pr,s,ps,rs,ab⟩ := (out _).mp m
    exact (out _).mpr ⟨pq,s,ps,rate_trans pq pr ps lt rs,ab⟩

theorem outer_extends (sp : Space V j x) (l : Ledger V j x c f) (ha : V.mem a c)
    (out : Outer V c f a t) : t = V.app f a := by
  refine sub_eq (V := V) (outer_bound l out ha (fun _ h => h)) ?_
  intro q h
  have cut := score_cut (l.2.2 _ ha)
  obtain ⟨pq,r,hr,lt⟩ := cut.2.1 _ h
  refine (out _).mpr ⟨pq,r,(cut.2.1 _ hr).1,lt,?_⟩
  rintro p ⟨m,inc,cov⟩
  obtain ⟨n,hn,all⟩ := compact sp ((l.1 _).mp ha) m (fun i hi => (l.1 _).mp (m.2 _ hi).1) cov
  have sub : V.sub a (V.app p n) := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := all z hz
    exact inc_all (V := V) m inc hn hi z hz
  exact ⟨n,hn,score_mono sp l ha (m.2 _ hn).1 sub _ hr⟩

end
end IU11121.ProductSpace

