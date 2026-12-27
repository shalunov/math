import IU11121PlaneEvents
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

variable {b' c' f' g' μ y' : V.obj}
def Axis (V : ZFCModel.{0}) (j x y v p : V.obj) :=
  ∃ h, Lens V j x V.omega y h p ∧
    ∀ n, V.mem n V.omega → V.app h n = V.ordered v n

theorem axis_map (ax : Space V j x) (ay : Space V V.omega y)
    (pr : ProdSet V.toSets V.two V.omega j) (hv : V.mem v V.two) :
    ∃ p, Axis V j x y v p := by
  obtain ⟨T,hT⟩ := V.relate V.omega j (V.env v)
    (fun z => z 1 = V.ordered (z 2) (z 0)) (by sets16410)
  obtain ⟨h,mh,sel⟩ := select hT (fun n hn => ⟨_,(pr _).mpr ⟨v,n,hv,hn,rfl⟩,rfl⟩)
  have ev (n) (hn : V.mem n V.omega) : V.app h n = V.ordered v n := sel n hn
  have ih : V.InjOn h V.omega := fun _ _ a b e =>
    (ordered_inj (M := V) ((ev _ a).symm.trans (e.trans (ev _ b)))).2
  obtain ⟨p,mp,rp⟩ := project_map ax ay mh
  exact ⟨p,h,⟨mh,ih,mp,rp⟩,ev⟩

def SquareRead (V : ZFCModel.{0}) (x p q l z : V.obj) :=
  (∃ Y, V.Map z x Y) ∧ ∀ r, V.mem r x →
    V.app z r = V.ordered (V.app l (V.app p r)) (V.app l (V.app q r))

theorem square_reader (mp : V.Map p x y) (mq : V.Map q x y) (ml : V.Map l y y') :
    ∃ z, SquareRead V x p q l z := by
  obtain ⟨Y,pr⟩ := V.cartesian y' y'
  obtain ⟨T,hT⟩ := V.relate x Y (push p (push q (V.env l)))
    (fun s => ∃ a d u v, V.atPair (s 2) (s 0) a ∧ V.atPair (s 3) (s 0) d ∧
      V.atPair (s 4) a u ∧ V.atPair (s 4) d v ∧ s 1 = V.ordered u v) (by sets16410)
  obtain ⟨z,mz,sel⟩ := select hT (by
    intro r hr
    have a := mp.2 _ hr
    have d := mq.2 _ hr
    exact ⟨_,(pr _).mpr ⟨_,_,(ml.2 _ a.1).1,(ml.2 _ d.1).1,rfl⟩,
      _,_,_,_,a.2,d.2,(ml.2 _ a.1).2,(ml.2 _ d.1).2,rfl⟩)
  refine ⟨z,⟨_,mz⟩,?_⟩
  intro r hr
  obtain ⟨a,d,u,v,pa,qd,au,dv,eq⟩ := sel r hr
  change V.atPair p r a at pa
  change V.atPair q r d at qd
  rw [map_at mp pa,map_at mq qd,map_at ml au,map_at ml dv]
  exact eq

variable (P : Data V j x b c f g) (Q : Data V V.omega y b' c' f' g')
  (dist : Distribution V y b' g' l i d μ)

include P Q dist in
theorem axis_pull (ax : Axis V j x y v p) (ha : V.mem a d) :
    ∃ u, V.mem u b ∧ V.app g u = V.app μ a ∧
      ∀ r, V.mem r u ↔ V.mem r x ∧ V.mem (V.app l (V.app p r)) a := by
  obtain ⟨_,ls,_⟩ := ax
  obtain ⟨s,hs,pr,eq⟩ := dist.2 _ ha
  obtain ⟨u,hu,pu,e,_⟩ := ls.law_readout P Q hs
  refine ⟨u,hu,e.trans eq.symm,fun r => ?_⟩
  rw [pu,pr]
  exact and_congr_right fun hr => and_iff_right (ls.mp.2 _ hr).1

include P Q dist in
theorem both_pull {v' : V.obj} (ax : Axis V j x y v p) (ay : Axis V j x y v' q)
    (sq : SquareRead V x p q l z)
    (ha : V.mem a d) (hs : V.mem s d) (pr : ProdSet V.toSets a s t) :
    ∃ r w e, V.mem r b ∧ V.mem w b ∧ V.mem e b ∧
      V.app g r = V.app μ a ∧ V.app g w = V.app μ s ∧
      Intersection V.toSets r w e ∧ Pre V.toSets x z t e := by
  obtain ⟨r,hr,er,vr⟩ := axis_pull P Q dist ax ha
  obtain ⟨w,hw,ew,vw⟩ := axis_pull P Q dist ay hs
  obtain ⟨e,meet⟩ := intersection V.laws r w
  refine ⟨r,w,e,hr,hw,P.cap hr hw meet,er,ew,meet,fun a => ?_⟩
  rw [meet,vr,vw]
  constructor
  · rintro ⟨⟨h,r⟩,_,s⟩
    exact ⟨h,by rw [sq.2 _ h,prod_mem pr]; exact ⟨r,s⟩⟩
  rintro ⟨h,m⟩
  rw [sq.2 _ h,prod_mem pr] at m
  exact ⟨⟨h,m.1⟩,h,m.2⟩

def IndependentPlane (V : ZFCModel.{0}) (j x b g y l i d μ t u z ρ : V.obj) :=
  ProdSet V.toSets V.two V.omega j ∧ FairProduct V.toSets V.two j x b g ∧
  Product V.toSets i d i d t u ∧ Distribution V x b g z t u ρ ∧
  FirstMarginal V.toSets d i μ ρ ∧
  (∀ a, V.mem a d → ∃ w, ProdSet V.toSets i a w ∧ V.app ρ w = V.app μ a) ∧
  ∃ p q, Axis V j x y V.empty p ∧ Axis V j x y V.one q ∧ SquareRead V x p q l z

include P Q dist in
theorem plane_law (fair : FairProduct V.toSets V.two j x b g) (rank : Ranks V y b' g' l) :
    ∃ t u z ρ, IndependentPlane V j x b g y l i d μ t u z ρ := by
  obtain ⟨p,ax⟩ := axis_map P.alg.1 Q.alg.1 fair.1 ((Forcing.two_iff V.laws _).mpr (.inl rfl))
  obtain ⟨q,ay⟩ := axis_map P.alg.1 Q.alg.1 fair.1 ((Forcing.two_iff V.laws _).mpr (.inr rfl))
  obtain ⟨_,ml⟩ := rank.1
  obtain ⟨z,sq⟩ := square_reader (V := V) ax.choose_spec.1.mp ay.choose_spec.1.mp ml
  obtain ⟨t,u,prod⟩ := plane_events (V := V) dist.1.1
  have full := dist.1.1.2.1
  have norm := V.laws.ext _ _ fun z => (dist.1.2.2.2.2.1 z).trans (P.full z).symm
  obtain ⟨ρ,dr⟩ := plane_distribution P prod sq.1.choose_spec (by
    rintro w ⟨a,s,ha,hs,pr⟩
    obtain ⟨_,_,e,_,_,he,_,_,_,pre⟩ := both_pull P Q dist ax ay sq ha hs pr
    exact ⟨e,he,pre⟩) (by
    obtain ⟨r,w,e,hr,hw,he,er,ew,cap,pre⟩ := both_pull P Q dist ax ay sq full full prod.1
    exact ⟨e,he,(P.full_inter hr hw (ew.trans norm) cap).trans (er.trans norm),pre⟩)
  refine ⟨t,u,z,ρ,fair.1,fair,prod,dr,?_,?_,p,q,ax,ay,sq⟩
  · intro a ha
    obtain ⟨v,pr⟩ := V.cartesian a i
    obtain ⟨r,w,e,hr,hw,_,er,ew,cap,pre⟩ := both_pull P Q dist ax ay sq ha full pr
    obtain ⟨s,_,ps,eq⟩ := dr.2 _ (prod.2.2.1 v ⟨a,i,ha,full,pr⟩)
    refine ⟨v,pr,?_⟩
    rw [eq,pre_eq (V := V) ps pre,P.full_inter hr hw (ew.trans norm) cap,er]
  intro a ha
  obtain ⟨v,pr⟩ := V.cartesian i a
  obtain ⟨r,w,e,hr,hw,_,er,ew,cap,pre⟩ := both_pull P Q dist ax ay sq full ha pr
  obtain ⟨s,_,ps,eq⟩ := dr.2 _ (prod.2.2.1 v ⟨i,a,full,ha,pr⟩)
  have cap' : Intersection V.toSets w r e := fun z => (cap z).trans and_comm
  refine ⟨v,pr,?_⟩
  rw [eq,pre_eq (V := V) ps pre,P.full_inter hw hr (er.trans norm) cap',ew]

end
end IU11121.ProductSpace
