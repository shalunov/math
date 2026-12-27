import IU11122SmallEvents
set_option maxHeartbeats 8500000
set_option maxRecDepth 3400
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

def CloseOff (V : ZFCModel.{0}) (a d t : V.obj) :=
  ∀ z, ¬ V.mem z t → (V.mem z a ↔ V.mem z d)

def Approx (V : ZFCModel.{0}) (b c μ a : V.obj) :=
  ∀ M : N V, 0 < M → ∃ d t, V.mem d c ∧ V.mem t b ∧ Small V μ t M.val ∧ CloseOff V a d t

theorem approx_class (pr : Probability V.toSets x b μ) (c : V.obj) :
    ∃ o, ∀ a, V.mem a o ↔ V.mem a b ∧ Approx V b c μ a := by
  obtain ⟨_,mg⟩ := pr.2.1
  obtain ⟨o,ho⟩ := V.cut b (push b (push c (push μ (push V.omega (push V.empty (V.env V.one))))))
    (fun z => ∀ m, V.mem m (z 4) → m ≠ z 5 →
      ∃ d t v q, V.mem d (z 2) ∧ V.mem t (z 1) ∧ V.atPair (z 3) t v ∧
        q = V.ordered (z 6) m ∧ ¬ V.mem q v ∧ CloseOff V (z 0) d t)
    (by unfold CloseOff; int16410)
  refine ⟨o,fun a => (ho a).trans (and_congr_right fun _ => ?_)⟩
  constructor
  · intro sel m hm
    obtain ⟨d,t,v,q,hd,ht,mv,eq,nq,h⟩ := sel m.val m.num (N.pos.mp hm)
    have e : V.app μ t = v := map_at mg mv
    change q = V.ordered V.one m.val at eq
    subst v q
    exact ⟨d,t,hd,ht,nq,h⟩
  · intro h m mn mp
    obtain ⟨d,t,hd,ht,nq,he⟩ := h ⟨m,mn⟩ (N.pos.mpr mp)
    exact ⟨d,t,_,_,hd,ht,(mg.2 _ ht).2,rfl,nq,he⟩

theorem approx_binary (alg : Algebra V j x b) (pr : Probability V.toSets x b μ)
    (cl : FieldOf V j x c) (ha : Approx V b c μ a) (hd : Approx V b c μ d)
    (op : UnionOf V.toSets a d e ∨ Diff V.toSets a d e) : Approx V b c μ e := by
  intro M hm
  obtain ⟨u,t,hu,mt,st,cu⟩ := ha _ (double_pos hm)
  obtain ⟨v,w,hv,mw,sw,cv⟩ := hd _ (double_pos hm)
  obtain ⟨z,mz,un⟩ := event_cup alg mt mw
  have sz := small_cup pr mt mw un hm st sw
  have eq (i) (hi : ¬ V.mem i z) : (V.mem i a ↔ V.mem i u) ∧ (V.mem i d ↔ V.mem i v) :=
    ⟨cu i (fun h => hi ((un i).mpr (.inl h))),cv i (fun h => hi ((un i).mpr (.inr h)))⟩
  rcases op with h|h
  · obtain ⟨l,both⟩ := union_set V u v
    refine ⟨l,z,(cl l).mpr (local_cup ((cl _).mp hu) ((cl _).mp hv) both),mz,sz,?_⟩
    intro i hi
    rw [h i,both i,(eq i hi).1,(eq i hi).2]
  · obtain ⟨l,both⟩ := difference V.laws u v
    refine ⟨l,z,(cl l).mpr (local_diff ((cl _).mp hu) ((cl _).mp hv) both),mz,sz,?_⟩
    intro i hi
    rw [h i,both i,(eq i hi).1,(eq i hi).2]

theorem finite_density (alg : Algebra V j x b) (pr : Probability V.toSets x b μ)
    (cl : FieldOf V j x c) (ma : V.mem a b) : Approx V b c μ a := by
  obtain ⟨o,ho⟩ := approx_class pr c
  have sub : V.sub o b := fun i hi => ((ho i).mp hi).1
  have gen := field_gen alg cl
  have base : V.sub c o := by
    intro d hd
    refine (ho _).mpr ⟨gen.2.1 d hd,fun m _ => ⟨d,V.empty,hd,
      local_event alg (local_empty V j x),?_,fun _ _ => Iff.rfl⟩⟩
    unfold Small
    rw [pr.2.2.2.1]
    exact V.laws.empty_spec _
  have cup (d t w) (md : V.mem d o) (mt : V.mem t o) (u : UnionOf V.toSets d t w) :
      V.mem w o := by
    obtain ⟨e,me,un⟩ := event_cup alg (sub _ md) (sub _ mt)
    have eq := V.laws.ext e w fun i => (un i).trans (u i).symm
    exact (ho _).mpr ⟨eq ▸ me,approx_binary alg pr cl ((ho d).mp md).2 ((ho t).mp mt).2 (.inl u)⟩
  have sig : Sigma V.toSets x o := by
    refine ⟨fun i hi => pr.1.1 i (sub _ hi),base x ((cl x).mpr (local_full V j x)),?_,?_⟩
    · intro d t w md mt df
      exact (ho _).mpr ⟨pr.1.2.2.1 _ _ _ (sub _ md) (sub _ mt) df,
        approx_binary alg pr cl ((ho d).mp md).2 ((ho t).mp mt).2 (.inr df)⟩
    intro f t mf un
    obtain ⟨g,mg,inc,pref⟩ := prefix_maps mf cup
    have gu := prefix_un mf un pref
    refine (ho t).mpr ⟨pr.1.2.2.2 _ _ (map_widen mf sub) un,?_⟩
    intro m hm
    obtain ⟨n,u,hn,mu,du,su⟩ := small_remainder pr (map_widen mg sub) inc gu (double_pos hm)
    obtain ⟨d,w,hd,mw,sw,cw⟩ := ((ho _).mp (mg.2 n hn).1).2 _ (double_pos hm)
    obtain ⟨z,mz,uz⟩ := event_cup alg mu mw
    refine ⟨d,z,hd,mz,small_cup pr mu mw uz hm su sw,?_⟩
    intro i hi
    have lu := fun h => hi ((uz i).mpr (.inl h))
    have lw := fun h => hi ((uz i).mpr (.inr h))
    rw [← cw i lw]
    exact ⟨fun h => Classical.byContradiction fun no => lu ((du i).mpr ⟨h,no⟩),
      fun h => (gu i).mpr ⟨n,hn,h⟩⟩
  exact ((ho a).mp (gen.2.2 o sig base a ma)).2

end
end IU11122
