import IU11121CrossRow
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

variable {F' : W.obj}

theorem pair_map (pr : ProdSet V.toSets V.two V.omega i) : V.AtMost i V.omega := by
  obtain ⟨t,ht⟩ := V.cartesian V.omega V.omega
  have sub : V.sub V.two V.omega :=
    V.omega_ord.1 _ (V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1))
  exact ZFCModel.trans (M := V) (product_bound pr ht (sub_bound sub) (V.refl_bound _)) (V.omega_square ht)

theorem track_injection (pr : ProdSet V.toSets V.two V.omega i)
    (mf : V.Map l i V.omega) (il : V.InjOn l i) (hv : V.mem v V.two) :
    ∃ r, V.Map r V.omega V.omega ∧ V.InjOn r V.omega ∧
      ∀ n, V.mem n V.omega → V.app r n = V.app l (V.ordered v n) := by
  obtain ⟨T,hT⟩ := V.relate V.omega V.omega (push v (V.env l))
    (fun z => ∃ t, t = V.ordered (z 2) (z 0) ∧ V.atPair (z 3) t (z 1)) (by sets16410)
  have hi (n) (hn : V.mem n V.omega) := (pr (V.ordered v n)).mpr ⟨_,_,hv,hn,rfl⟩
  obtain ⟨r,m,e⟩ := select hT (fun z hz => ⟨_,(mf.2 _ (hi _ hz)).1,_,rfl,(mf.2 _ (hi _ hz)).2⟩)
  have ev (n) (hn : V.mem n V.omega) : V.app r n = V.app l (V.ordered v n) := by
    obtain ⟨t,eq,ed⟩ := e n hn
    exact (map_at mf ed).symm.trans (congrArg (V.app l) eq)
  refine ⟨r,m,?_,ev⟩
  intro a d ha hd eq
  rw [ev _ ha,ev _ hd] at eq
  exact (ordered_inj (M := V) (il _ _ (hi _ ha) (hi _ hd) eq)).2

def Recurrent (V : ZFCModel.{0}) (a : V.obj) :=
  V.Map a V.omega V.two ∧ ∀ v n, V.mem v V.two → V.mem n V.omega →
    ∃ t, V.mem t V.omega ∧ ¬ V.mem t n ∧ V.app a t = v

def Track {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (F' U : W.obj) (l v : V.obj) :=
  (∃ Y, Space W W.omega Y ∧ W.Map U (R.old k) Y) ∧ W.InjOn U (R.old k) ∧
  (∀ a, W.mem a (R.old k) → Recurrent W (W.app U a)) ∧
  ∀ a n, V.mem a k → V.mem n V.omega →
    W.app (W.app U (R.old a)) (R.old n) =
      W.app F' (R.old (V.ordered a (V.app l (V.ordered v n))))

include G in
theorem split_track (arr : ArrayBit R F') (pr : ProdSet V.toSets V.two V.omega i)
    (mf : V.Map l i V.omega) (il : V.InjOn l i) (hv : V.mem v V.two) :
    ∃ U, Track R F' U l v := by
  obtain ⟨r,mr,ir,read⟩ := track_injection pr mf il hv
  obtain ⟨Y,sy⟩ := W.map_space W.omega W.two
  have old (n) (hn : W.mem n W.omega) : ∃ t, V.mem t V.omega ∧ R.old t = n :=
    (R.membership _ _).mp ((lift_omega R).symm ▸ hn)
  have row (a n) (ha : W.mem a (R.old k)) (hn : W.mem n W.omega) :
      W.mem (W.ordered a (W.app (R.old r) n)) (R.old R.bits) := by
    obtain ⟨z,hz,rfl⟩ := (R.membership _ _).mp ha
    obtain ⟨t,ht,rfl⟩ := old _ hn
    rw [(lift_map R mr).2 _ ht,← lift_ordered R,lift_mem]
    exact (R.product.1 _).mpr ⟨z,_,hz,(mr.2 _ ht).1,rfl⟩
  have mr' := (lift_map R mr).1
  rw [lift_omega] at mr'
  obtain ⟨T,hT⟩ := W.relate (R.old k) Y (push W.omega (push (R.old r) (W.env F')))
    (fun z => ∀ n, W.mem n (z 2) → ∃ t p y, W.atPair (z 3) n t ∧ p = W.ordered (z 0) t ∧
      W.atPair (z 4) p y ∧ W.atPair (z 1) n y) (by sets16410)
  obtain ⟨U,mU,sel⟩ := select hT (by
    intro a ha
    obtain ⟨S,hS⟩ := W.relate W.omega W.two (push (R.old r) (push a (W.env F')))
      (fun z => ∃ t p, W.atPair (z 2) (z 0) t ∧ p = W.ordered (z 3) t ∧ W.atPair (z 4) p (z 1))
      (by sets16410)
    obtain ⟨u,mu,e⟩ := select hS (fun n hn => ⟨_,(arr.1.2 _ (row _ _ ha hn)).1,
      _,_,(mr'.2 _ hn).2,rfl,(arr.1.2 _ (row _ _ ha hn)).2⟩)
    refine ⟨u,(sy _).mpr mu,fun n hn => ?_⟩
    obtain ⟨t,p,et,ep,ef⟩ := e n hn
    exact ⟨t,p,_,et,ep,ef,(mu.2 _ hn).2⟩)
  have ev (a n) (ha : V.mem a k) (hn : V.mem n V.omega) :
      W.app (W.app U (R.old a)) (R.old n) = W.app F' (R.old (V.ordered a (V.app r n))) := by
    have ao := (lift_mem R _ _).mpr ha
    have no := (lift_mem R _ _).mpr hn
    rw [lift_omega] at no
    obtain ⟨t,p,y,et,ep,ef,eu⟩ := sel _ ao _ no
    have eq := (map_at mr' et).symm.trans ((lift_map R mr).2 _ hn)
    refine (map_at ((sy _).mp (mU.2 _ ao).1) eu).trans ((map_at arr.1 ef).symm.trans ?_)
    exact congrArg (W.app F') (ep.trans ((congrArg (W.ordered _) eq).trans (lift_ordered R _ _).symm))
  refine ⟨U,⟨Y,sy,mU⟩,?_,?_,fun a n ha hn => by rw [ev _ _ ha hn,read n hn]⟩
  · intro z w hz hw eq
    obtain ⟨a,ha,rfl⟩ := (R.membership _ _).mp hz
    obtain ⟨d,hd,rfl⟩ := (R.membership _ _).mp hw
    by_contra no
    obtain ⟨n,hn,diff⟩ := distinct_columns R G arr ha hd (fun l => no (congrArg R.old l)) mr ir
    exact diff (by rw [← ev a n ha hn,← ev d n hd hn,eq])
  intro z hz
  refine ⟨(sy _).mp (mU.2 _ hz).1,?_⟩
  obtain ⟨a,ha,rfl⟩ := (R.membership _ _).mp hz
  intro u n hu hn
  obtain ⟨v,hv,rfl⟩ := (R.membership V.two _).mp ((lift_two R).symm ▸ hu)
  obtain ⟨b,hb,rfl⟩ := old _ hn
  obtain ⟨t,ht,nt,e⟩ := recurring R G arr ha mr ir hv hb
  exact ⟨R.old t,by rw [← lift_omega R,lift_mem]; exact ht,
    fun q => nt ((lift_mem R _ _).mp q),(ev _ _ ha ht).trans e⟩

end
end IU11121.ProductSpace
