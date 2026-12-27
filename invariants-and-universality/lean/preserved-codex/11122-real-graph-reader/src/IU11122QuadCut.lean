import IU11122NestedBands

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

variable {m α β δ γ π ρ θ : V.obj} {A₀ B₀ C₀ D₀ M₀ N₀ : N V}

theorem limit4_set (V : ZFCModel.{0}) (d f : V.obj) :
    ∃ y, Limit4 V V.omega d f y := by
  obtain ⟨Q,_,hQ,_⟩ := ratio_codes V
  obtain ⟨y,hy⟩ := V.cut Q (push d (push f (V.env V.omega))) (fun z =>
    ∃ i, V.mem i (z 3) ∧ Beyond V false (z 1) (z 2) i (z 0))
    (D.some ((D.atom V 0 4).both (dBeyond V false 2 3 0 1)))
  exact ⟨y,fun q => (hy q).trans (and_congr (hQ q) Iff.rfl)⟩

theorem limit4_normal (hd : Dyadic V d) (hf : PathRun V b f) (lim : Limit4 V V.omega d f y) :
    Normalized V y := by
  obtain ⟨o,w⟩ := low_set (1 : N V) 1
  have ho := weight_unit N.one_pos w
  let u := bandRat hd hf true 0
  have pu : PosRat V.toSets u := positive (next_pos _) (scale_positive hd _)
  have mo : V.mem u o := by
    apply (ho _).mpr
    refine ⟨pu,(frac_lt (A := numerator4 hf 0+1) (C := 1) (scale_positive hd 0) N.one_pos).mpr ?_⟩
    rw [mul_one,one_mul,num_start,scale_start,mul_add,mul_one]
    exact plus_incr _ (next_pos _)
  have out : ¬ V.mem u y := fun m => rat_irrefl pu (band_upper hd hf lim m 0)
  refine ⟨⟨⟨u,pu,out⟩,?_,?_⟩,?_,o,ho,?_,fun e => out (e.symm ▸ mo)⟩
  · intro q m
    obtain ⟨pq,i,l⟩ := (limit4_spec hd hf lim).mp m
    obtain ⟨t,pt,a,b⟩ := rate_between pq (lt_pos pq l) l
    exact ⟨pq,t,(limit4_spec hd hf lim).mpr ⟨pt,i,b⟩,a⟩
  · intro q r pq mr l
    obtain ⟨pr,i,h⟩ := (limit4_spec hd hf lim).mp mr
    exact (limit4_spec hd hf lim).mpr ⟨pq,i,rate_trans pq pr (lt_pos pr h) l h⟩
  · have p : 0 < numerator4 hf 0 := by rw [num_start]; exact N.one_pos
    let m := scale4 hd 0
    exact nonempty_set (M := V) ((limit4_spec hd hf lim).mpr
      ⟨positive p (next_pos m),0,(frac_lt (next_pos m) (scale_positive hd 0)).mpr
        (mul_lt_mul_of_pos_left (plus_incr m N.one_pos) p)⟩)
  · intro q mq
    have p := ((lim q).mp mq).1
    exact (ho q).mpr ⟨p,rate_trans p pu (upper_one V) (band_upper hd hf lim mq 0) ((ho u).mp mo).2⟩

def CantorChart (V : ZFCModel.{0}) (d I F : V.obj) :=
  Dyadic V d ∧ Interval V.toSets I ∧ V.Map F (V.power V.omega) I ∧
  ∀ b, V.sub b V.omega → ∃ f, PathRun V b f ∧ Limit4 V V.omega d f (V.app F b)

theorem make_chart (hd : Dyadic V d) (int : Interval V.toSets I) :
    ∃ F, CantorChart V d I F := by
  obtain ⟨r,hr⟩ := V.relate (V.power V.omega) I
    (push d (push V.omega (push V.empty (V.env V.one))))
    (fun z => ∃ f, Path4 V (z 3) (z 4) (z 5) (z 0) f ∧ Limit4 V (z 3) (z 2) f (z 1))
    (D.some ((dPath4 V 7 8 9 1 0).both (dLimit4 V 7 6 0 2)))
  obtain ⟨F,mF,sel⟩ := select hr (by
    intro b _
    obtain ⟨f,hf⟩ := path_exists V b
    obtain ⟨y,hy⟩ := limit4_set V d f
    exact ⟨y,interval_normalized int (limit4_normal hd hf hy),f,hf,hy⟩)
  exact ⟨F,hd,int,mF,fun b sub => sel _ ((V.laws.power_spec _ _).mpr sub)⟩

theorem chart_normal (ch : CantorChart V d I F) (sb : V.sub b V.omega) :
    Normalized V (V.app F b) :=
  normalized_interval ch.2.1 (ch.2.2.1.2 _ ((V.laws.power_spec _ _).mpr sb)).1

theorem chart_unique (ch : CantorChart V d I F) (sb : V.sub b V.omega)
    (hf : PathRun V b f) (lim : Limit4 V V.omega d f y) : V.app F b = y := by
  obtain ⟨g,hg,lg⟩ := ch.2.2.2 b sb
  apply V.laws.ext
  intro q
  rw [limit4_spec ch.1 hg lg,limit4_spec ch.1 hf lim]
  apply and_congr_right; intro _
  apply exists_congr; intro i
  unfold bandRat
  rw [prefix_num hg hf i (fun _ _ => Iff.rfl)]

theorem same_bits_succ (V : ZFCModel.{0}) (b c n : V.obj) :
    SameBits V b c (V.succ n) ↔ SameBits V b c n ∧ (V.mem n b ↔ V.mem n c) := by
  exact ⟨fun h => ⟨fun i m => h i ((V.mem_succ _ _).mpr (.inl m)),h _ ((V.mem_succ _ _).mpr (.inr rfl))⟩,
    fun ⟨h,e⟩ i hi => ((V.mem_succ _ _).mp hi).elim (h i) (fun eq => eq.symm ▸ e)⟩

theorem split_bits (ch : CantorChart V d I F) (sb : V.sub b V.omega) (sc : V.sub c V.omega)
    (i : N V) (eq : SameBits V b c i.val) (n : ¬ V.mem i.val b) (m : V.mem i.val c) :
    V.app F b ≠ V.app F c := by
  obtain ⟨f,hf,lf⟩ := ch.2.2.2 b sb
  obtain ⟨g,hg,lg⟩ := ch.2.2.2 c sc
  have pp := scale_positive ch.1 (i+1)
  have pu : PosRat V.toSets (bandRat ch.1 hf true (i+1)) := positive (next_pos _) pp
  have k : RatLT V.toSets (bandRat ch.1 hf true (i+1)) (bandRat ch.1 hg false (i+1)) := by
    apply (frac_lt (A := numerator4 hf (i+1)+1) (C := numerator4 hg (i+1)) pp pp).mpr
    rw [((num_step hf i).resolve_left (fun h => n h.1)).2,
        ((num_step hg i).resolve_right (fun h => h.1 m)).2,prefix_num hf hg i eq]
    exact times_lt (plus_incr _ N.one_pos) pp
  have hit := (limit4_spec ch.1 hg lg).mpr ⟨pu,i+1,k⟩
  intro e
  rw [← e] at hit
  exact rat_irrefl pu (band_upper ch.1 hf lf hit (i+1))

theorem chart_inj (ch : CantorChart V d I F) : V.InjOn F (V.power V.omega) := by
  intro b c mb mc e
  have sb := (V.laws.power_spec _ _).mp mb
  have sc := (V.laws.power_spec _ _).mp mc
  have ind := V.induct (push b (V.env c)) (fun z => SameBits V (z 1) (z 2) (z 0))
    (by unfold SameBits; int16410)
  have alln : ∀ n, V.mem n V.omega → SameBits V b c n := by
    apply ind
    · exact fun _ m => (V.laws.empty_spec _ m).elim
    intro i mi ih
    apply (same_bits_succ V b c i).mpr
    exact ⟨ih,fun m => Classical.byContradiction fun n =>
      split_bits ch sc sb ⟨i,mi⟩ (fun k mk => (ih k mk).symm) n m e.symm,
      fun m => Classical.byContradiction fun n => split_bits ch sb sc ⟨i,mi⟩ ih n m e⟩
  have key (i) (mi : V.mem i V.omega) :=
    ((same_bits_succ V b c i).mp (alln _ (V.laws.infinity.1.2 i mi))).2
  exact V.laws.ext _ _ fun i => ⟨fun m => (key i (sb _ m)).mp m,fun m => (key i (sc _ m)).mpr m⟩

end
end IU11122
