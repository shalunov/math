import IU11121FreshView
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

variable {W : ZFCModel.{0}}

def Draw (V : ZFCModel.{0}) (i h d a : V.obj) :=
  ∀ r, V.mem r a → ∃ t, V.mem t d ∧ Copies V h r i t

theorem draw_iff (sx : Space V j x) (sy : Space V i y) (Ls : Lens V j x i y h p)
    (ax : V.sub a x) (dy : V.sub d y) (pr : Pre V.toSets x p d t) :
    Draw V i h d a ↔ V.sub a t := by
  have eq (r) (hr : V.mem r x) (v) (hv : V.mem v y) :
      Copies V h r i v ↔ v = V.app p r := by
    have mv := (sy _).mp hv
    rw [copies_iff (V := V) Ls.mh ((sx _).mp hr) mv (fun _ m => m)
      (fun _ hz => (Ls.mh.2 _ hz).1)]
    exact ⟨fun e => V.map_ext mv ((sy _).mp (Ls.mp.2 _ hr).1) fun z hz =>
      (e z hz).trans (Ls.view _ hr _ hz).symm,fun e => e.symm ▸ Ls.view _ hr⟩
  refine forall_congr' fun r => forall_congr' fun m => ?_
  rw [pr,and_iff_right (ax _ m)]
  exact ⟨fun ⟨v,hv,cp⟩ => (eq _ (ax r m) v (dy _ hv)).mp cp ▸ hv,
    fun e => ⟨_,e,(eq _ (ax r m) _ (dy _ e)).mpr rfl⟩⟩

theorem possible_family (P : Data V j x b c f g) (i d m : V.obj) :
    ∃ D, ∀ a, V.mem a D ↔ Positive V.toSets b g a ∧ ∃ h, V.mem h m ∧ Draw V i h d a := by
  obtain ⟨r,mr⟩ := P.ext.1
  obtain ⟨D,hD⟩ := V.cut b (push g (push V.empty (push m (push i (V.env d)))))
    (fun z => (∃ t, V.atPair (z 1) (z 0) t ∧ t ≠ z 2) ∧
      ∃ h, V.mem h (z 3) ∧ Draw V (z 4) h (z 5) (z 0)) (by unfold Draw Copies; sets16410)
  refine ⟨D,fun a => (hD a).trans ?_⟩
  exact ⟨fun ⟨ha,⟨_,p,q⟩,h⟩ => ⟨⟨ha,fun e => q ((map_at mr p).symm.trans e)⟩,h⟩,
    fun ⟨⟨ha,q⟩,h⟩ => ⟨ha,⟨_,(mr.2 _ ha).2,q⟩,h⟩⟩

def ReadsEvent {V W : ZFCModel.{0}} {k : V.obj} (E : RandomOver V W k)
    (i h d : V.obj) := ∃ a, W.mem (E.old a) E.G ∧ Draw V i h d a

variable (R : RandomOver V W k) (G : Data V R.bits R.space R.events c f R.ν)

theorem in_ground {a : V.obj} (ha : W.mem (R.old a) R.G) : Positive V.toSets R.events R.ν a := by
  obtain ⟨t,ht,eq⟩ := R.conditions _ ha
  exact R.inj _ _ eq ▸ ht

include G Q in
theorem block_hits (hd : Positive V.toSets b' g' d)
    (valid : ∀ h, V.mem h m → V.Map h i R.bits ∧ V.InjOn h i)
    (fresh : ∀ u, FiniteSubset V.toSets u R.bits → ∃ h, V.mem h m ∧ Away V h i u) :
    ∃ h, V.mem h m ∧ ReadsEvent R i h d := by
  obtain ⟨D,read⟩ := possible_family G i d m
  have dense : Dense V.toSets R.events R.ν D := by
    refine ⟨fun _ l => ((read _).mp l).1,?_⟩
    intro a ha
    obtain ⟨u,fin,open'⟩ := fresh_view G Q ha hd
    obtain ⟨h,hm,away⟩ := fresh u fin
    obtain ⟨mh,ih⟩ := valid h hm
    obtain ⟨p,mp,rp⟩ := project_map G.alg.1 Q.alg.1 mh
    have lens : Lens V R.bits R.space i y h p := ⟨mh,ih,mp,rp⟩
    obtain ⟨t,pre⟩ := project_event (V := V) mp d
    obtain ⟨s,meet⟩ := intersection V.laws a t
    have pos := open' h p t s lens away pre meet
    exact ⟨s,(read _).mpr ⟨pos,h,hm,(draw_iff G.alg.1 Q.alg.1 lens (G.sub pos.1) (Q.sub hd.1) pre).mpr
      (fun z m => ((meet z).mp m).2)⟩,
      Forcing.agrees_sub V.laws G.probability (fun z m => ((meet z).mp m).1)⟩
  obtain ⟨a,ha,ag⟩ := R.meets D dense
  obtain ⟨_,h,hm,draw⟩ := (read _).mp ha
  exact ⟨h,hm,a,ag,draw⟩

include G Q in
theorem read_iff_filter (hd : V.mem d b') (Ls : Lens V R.bits R.space i y h p)
    (pre : Pre V.toSets R.space p d t) : ReadsEvent R i h d ↔ W.mem (R.old t) R.G := by
  have ht := (Ls.law G Q hd pre).1
  constructor
  · rintro ⟨a,ag,dr⟩
    have ha := in_ground R ag
    have sub := (draw_iff G.alg.1 Q.alg.1 Ls (G.sub ha.1) (Q.sub hd) pre).mp dr
    have nz : V.app R.ν t ≠ V.empty :=
      fun e => ha.2 (empty_bound (V := V) (e ▸ G.mono ha.1 ht sub))
    exact R.weaker _ _ ag ⟨ht,nz⟩ (Forcing.agrees_sub V.laws G.probability sub)
  intro tg
  exact ⟨t,tg,(draw_iff G.alg.1 Q.alg.1 Ls (G.sub ht) (Q.sub hd) pre).mpr (fun _ m => m)⟩

include G Q in
theorem avoids_null (hd : V.mem d b') (zero : V.app g' d = V.empty)
    (mh : V.Map h i R.bits) (ih : V.InjOn h i) : ¬ ReadsEvent R i h d := by
  obtain ⟨p,mp,rp⟩ := project_map G.alg.1 Q.alg.1 mh
  have lens : Lens V R.bits R.space i y h p := ⟨mh,ih,mp,rp⟩
  obtain ⟨t,_,pre,eq,_⟩ := lens.law_readout G Q hd
  intro hit
  exact (in_ground R ((read_iff_filter Q R G hd lens pre).mp hit)).2 (eq.trans zero)

end
end IU11121.ProductSpace
