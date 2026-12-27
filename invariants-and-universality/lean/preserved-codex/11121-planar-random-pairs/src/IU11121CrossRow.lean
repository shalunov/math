import IU11121CodePoint
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

variable {W : ZFCModel.{0}} (R : RandomOver V W k) (G : Data V R.bits R.space R.events c f R.ν)

variable {F' : W.obj}

theorem row_maps (pr : ProdSet V.toSets k V.omega j) (sub : V.sub u k)
    (ss : V.sub s V.omega) (ml : V.Map l V.omega V.omega) (il : V.InjOn l V.omega) :
    ∃ H, Bundle V s u j H ∧ ∀ n, V.mem n s → ∀ z, V.mem z u →
      V.app (V.app H n) z = V.ordered z (V.app l n) := by
  obtain ⟨Y,sy⟩ := V.map_space u j
  obtain ⟨T,hT⟩ := V.relate s Y (push u (V.env l)) (fun z =>
    ∀ w, V.mem w (z 2) → ∃ l y, V.atPair (z 3) (z 0) l ∧ y = V.ordered w l ∧ V.atPair (z 1) w y)
    (by sets16410)
  obtain ⟨H,mH,sel⟩ := select hT (by
    intro a ha
    obtain ⟨S,hS⟩ := V.relate u j (V.env (V.app l a))
      (fun z => z 1 = V.ordered (z 0) (z 2)) (by sets16410)
    obtain ⟨h,mh,spec⟩ := select hS (fun z hz =>
      ⟨_,(pr _).mpr ⟨_,_,sub _ hz,(ml.2 _ (ss _ ha)).1,rfl⟩,rfl⟩)
    exact ⟨h,(sy _).mpr mh,fun z hz => ⟨_,_,(ml.2 _ (ss _ ha)).2,spec z hz,(mh.2 _ hz).2⟩⟩)
  have read (n) (hn : V.mem n s) (z) (hz : V.mem z u) :
      V.app (V.app H n) z = V.ordered z (V.app l n) := by
    obtain ⟨t,y,eq,ey,ed⟩ := sel _ hn z hz
    exact (map_at ((sy _).mp (mH.2 _ hn).1) ed).trans
      (ey.trans (congrArg (V.ordered z) (map_at ml eq).symm))
  refine ⟨H,⟨⟨_,mH⟩,fun a ha => ⟨(sy _).mp (mH.2 _ ha).1,?_⟩,?_⟩,read⟩
  · intro z w hz hw e
    rw [read _ ha z hz,read _ ha w hw] at e
    exact (ordered_inj (M := V) e).1
  intro a d z w ha hd hz hw e
  rw [read _ ha z hz,read _ hd w hw] at e
  exact il _ _ (ss _ ha) (ss _ hd) (ordered_inj (M := V) e).2

include G in
theorem row_pattern (arr : ArrayBit R F') (fin : FiniteSubset V.toSets u k) (ma : V.Map a u V.two)
    (ss : V.sub s V.omega) (big : ¬ FiniteSet V s)
    (ml : V.Map l V.omega V.omega) (il : V.InjOn l V.omega) :
    ∃ n, V.mem n s ∧ ∀ z, V.mem z u →
      W.app F' (R.old (V.ordered z (V.app l n))) = R.old (V.app a z) := by
  obtain ⟨H,bu,sel⟩ := row_maps R.product.1 fin.1 ss ml il
  obtain ⟨y,b',_,_,g',Q⟩ := Data.for_bits V u
  have fu : FiniteSubset V.toSets u u := ⟨fun _ m => m,fin.2⟩
  obtain ⟨d,hd,cy,_⟩ := cylinder Q.alg fu ma
  obtain ⟨dc,_,pos⟩ := cylinder_value Q.alg.1 Q.led fu ma cy Q.alg.1
  have pv : Positive V.toSets b' g' d := ⟨hd,by rwa [Q.same dc]⟩
  obtain ⟨n,hn,hit⟩ := bundle_hits Q R G pv bu big
  obtain ⟨mh,ih⟩ := bu.2.1 _ hn
  obtain ⟨p,mp,rp⟩ := project_map G.alg.1 Q.alg.1 mh
  refine ⟨n,hn,fun z hz => ?_⟩
  rw [← sel _ hn _ hz]
  exact read_basic_forward Q R G ⟨mh,ih,mp,rp⟩ arr fu ma cy hit z hz

include G in
theorem distinct_columns (arr : ArrayBit R F') (ha : V.mem a k) (hd : V.mem d k) (ne : a ≠ d)
    (ml : V.Map l V.omega V.omega) (il : V.InjOn l V.omega) :
    ∃ n, V.mem n V.omega ∧
      W.app F' (R.old (V.ordered a (V.app l n))) ≠ W.app F' (R.old (V.ordered d (V.app l n))) := by
  have au := (Forcing.finite_singleton V.laws ha)
  have du := (Forcing.finite_singleton V.laws hd)
  obtain ⟨u,fin,aa,dd⟩ := finite_join au du
  have am := aa _ ((Forcing.singleton_iff V.laws _ _).mpr rfl)
  have dm := dd _ ((Forcing.singleton_iff V.laws _ _).mpr rfl)
  obtain ⟨T,hT⟩ := V.relate u V.two (push a (push V.empty (V.env V.one)))
    (fun z => (z 0 = z 2 ∧ z 1 = z 3) ∨ (z 0 ≠ z 2 ∧ z 1 = z 4)) (by sets16410)
  obtain ⟨q,mq,vals⟩ := select hT (by
    intro z _
    by_cases h : z = a
    · exact ⟨_,(Forcing.two_iff V.laws _).mpr (.inl rfl),.inl ⟨h,rfl⟩⟩
    exact ⟨_,(Forcing.two_iff V.laws _).mpr (.inr rfl),.inr ⟨h,rfl⟩⟩)
  obtain ⟨n,hn,v⟩ := row_pattern R G arr fin mq (fun _ h => h) (infinite_omega V) ml il
  refine ⟨n,hn,?_⟩
  rw [v _ am,v _ dm]
  have eq : V.app q a = V.empty := ((vals _ am).resolve_right (fun t => t.1 rfl)).2
  have eq' : V.app q d = V.one := ((vals _ dm).resolve_left (fun t => ne t.1.symm)).2
  rw [eq,eq']
  exact fun h => Forcing.one_ne V.laws (R.inj _ _ h.symm)

include G in
theorem recurring (arr : ArrayBit R F') (ha : V.mem a k)
    (ml : V.Map l V.omega V.omega) (il : V.InjOn l V.omega) (hv : V.mem v V.two)
    (hn : V.mem n V.omega) :
    ∃ t, V.mem t V.omega ∧ ¬ V.mem t n ∧
      W.app F' (R.old (V.ordered a (V.app l t))) = R.old v := by
  obtain ⟨s,ds⟩ := difference V.laws V.omega n
  have big : ¬ FiniteSet V s := by
    intro fs
    exact infinite_omega V (finite_union (finite_num V hn) fs
      (fun z => by rw [ds]; have h := V.omega_ord.1 n hn z; tauto))
  obtain ⟨m,e⟩ := Forcing.singleton_map V.laws a hv
  obtain ⟨t,ht,val⟩ := row_pattern R G arr (Forcing.finite_singleton V.laws ha) m
    (fun _ m => ((ds _).mp m).1) big ml il
  exact ⟨t,((ds _).mp ht).1,((ds _).mp ht).2,
    (val a ((Forcing.singleton_iff V.laws _ _).mpr rfl)).trans (congrArg R.old e)⟩

end
end IU11121.ProductSpace
