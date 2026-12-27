import IU11121ReadMeet
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

variable {W : ZFCModel.{0}} (R : RandomOver V W k) {F' T : W.obj} {c' f' : V.obj}
variable (G : Data V R.bits R.space R.events c' f' R.ν)
variable (P : Data V V.omega x b c f g) (Lx : Lens V R.bits R.space V.omega x h p)

theorem rank_lex_of_lt (Q : Data V V.omega x b c f g) (rank : Ranks V x b g l)
    (ha : V.mem a x) (hd : V.mem d x) (lt : LT V.toSets (V.app l a) (V.app l d)) :
    LexBit V a d := by
  rcases lex_cases ((Q.alg.1 _).mp ha) ((Q.alg.1 _).mp hd) with e|lt'|lt'
  · exact (lt.2 (congrArg (V.app l) e)).elim
  · exact lt'
  exact (lt.2 (sub_eq (V := V) lt.1 (rank_mono Q rank hd ha lt'))).elim

include P G Lx in
theorem read_real_ray {X B' C' F'' G' L : W.obj}
    (arr : ArrayBit R F') (bl : BlockRead R F' h T) (recT : Recurrent W T)
    (rank : Ranks V x b g l) (unit : OpenUnit V (V.app g x) i)
    (Q : Data W W.omega X B' C' F'' G') (rW : Ranks W X B' G' L)
    (hr : V.mem r x) (hi : V.mem (V.app l r) i) (ray : Ray V.toSets i (V.app l r) a)
    (pr : Pre V.toSets x l a d) :
    ReadsEvent R V.omega h d ↔ LT W.toSets (W.app L T) (W.app L (R.old r)) := by
  obtain ⟨u,hu,eq,pu⟩ := rank_pull_ray P rank unit hi ray
  obtain rfl := pre_eq (V := V) pu pr
  obtain ⟨v,hv,lv,ev⟩ := rank.2 _ hr
  have mr := (P.alg.1 _).mp hr
  have sub : V.sub u v := by
    intro t ht
    obtain ⟨tx,ti⟩ := (pu _).mp ht
    exact (lv _).mpr ⟨tx,rank_lex_of_lt P rank tx hr (((ray _).mp ti).2)⟩
  rw [read_equimass R G P Lx hu hv sub (eq.trans ev),read_lex R G P Lx arr bl mr lv]
  have tw := (Q.alg.1 _).mpr recT.1
  have rw' := (Q.alg.1 _).mpr (lift_stream R mr)
  exact ⟨fun lt => ⟨rank_mono Q rW tw rw' lt,rank_strict Q rW recT rw' lt⟩,
    rank_lex_of_lt Q rW tw rw'⟩

theorem combine_views (sx : Space V V.omega x)
    (wide : Lens V R.bits R.space j y w q) (axis : Lens V j y V.omega x z s) :
    ∃ h p, Lens V R.bits R.space V.omega x h p ∧
      (∀ n, V.mem n V.omega → V.app h n = V.app w (V.app z n)) ∧
      ∀ t, V.mem t R.space → V.app p t = V.app s (V.app q t) := by
  obtain ⟨U,hU⟩ := V.relate V.omega R.bits (push z (V.env w))
    (fun f => ∃ m, V.atPair (f 2) (f 0) m ∧ V.atPair (f 3) m (f 1)) (by sets16410)
  obtain ⟨h,mh,rel⟩ := select hU (fun t ht => ⟨_,(wide.mh.2 _ (axis.mh.2 _ ht).1).1,_,
    (axis.mh.2 _ ht).2,(wide.mh.2 _ (axis.mh.2 _ ht).1).2⟩)
  have ev (n) (hn : V.mem n V.omega) : V.app h n = V.app w (V.app z n) := by
    obtain ⟨m,zm,wm⟩ := rel _ hn
    change V.atPair z n m at zm
    change V.atPair w m (V.app h n) at wm
    rw [map_at axis.mh zm,map_at wide.mh wm]
  obtain ⟨p,mp,vp⟩ := project_map R.product.2.1 sx mh
  refine ⟨h,p,⟨mh,?_,mp,vp⟩,ev,?_⟩
  · intro n m hn hm eq
    rw [ev _ hn,ev _ hm] at eq
    exact axis.ih _ _ hn hm (wide.ih _ _ (axis.mh.2 _ hn).1 (axis.mh.2 _ hm).1 eq)
  intro t ht
  have tq := (wide.mp.2 _ ht).1
  apply V.map_ext ((sx _).mp (mp.2 _ ht).1) ((sx _).mp (axis.mp.2 _ tq).1)
  intro n hn
  rw [vp _ ht _ hn,ev _ hn,axis.view _ tq _ hn,wide.view _ ht _ (axis.mh.2 _ hn).1]

end
end IU11121.ProductSpace
