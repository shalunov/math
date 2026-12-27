import IU11122Tail
set_option maxHeartbeats 8500000
set_option maxRecDepth 3400
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

theorem tail_bound (alg : Algebra V j x b) (pr : Probability V.toSets x b μ)
    (mf : V.Map f V.omega b) (dy : Dyadic V d) (budget : Budgeted V μ d f)
    (hi : V.mem i V.omega) (seg : Segment V f i V.omega a) :
    Small V μ a (V.app d i) := by
  obtain ⟨m,mm,hm⟩ := masked pr.1 mf i V.omega
  have un : UnionSeq V.toSets m a := by
    intro z
    rw [(segment_iff mf (fun _ h => h : V.sub V.omega V.omega)).mp seg z]
    exact ⟨fun ⟨n,hn,h⟩ => ⟨n,hn,(hm n hn z).mpr ⟨hn,h⟩⟩,
      fun ⟨n,hn,h⟩ => ⟨n,(hm n hn z).mp h⟩⟩
  obtain ⟨w,mw,inc,pref⟩ := prefix_maps mm (by
    intro u v t mu mv uv
    obtain ⟨l,ml,ul⟩ := event_cup alg mu mv
    exact (V.laws.ext l t fun z => (ul z).trans (uv z).symm) ▸ ml)
  intro bad
  obtain ⟨n,hn,h⟩ := (pr.2.2.2.2.2.2 w a mw inc (prefix_un mm un pref) _).mp bad
  have sn := V.laws.infinity.1.2 n hn
  refine finite_budget pr mf dy budget hi sn (mw.2 n hn).1 ?_ h
  apply (segment_iff mf (V.omega_ord.1 _ sn)).mpr
  intro z
  rw [(joined_iff mm sn).mp (pref n hn) z]
  exact exists_congr fun l => and_congr_right fun hl =>
    (hm l (V.omega_ord.1 _ sn _ hl) z).trans (and_iff_right (V.omega_ord.1 _ sn _ hl))

def EventuallyOff (V : ZFCModel.{0}) (f z : V.obj) :=
  ∃ i, V.mem i V.omega ∧ ∀ n, V.mem n V.omega → ¬ V.mem n i → ¬ V.mem z (V.app f n)

/-- The exact limsup, with no restriction to externally standard indices. -/
theorem null_limsup (alg : Algebra V j x b) (pr : Probability V.toSets x b μ)
    (mf : V.Map f V.omega b) (dy : Dyadic V d) (budget : Budgeted V μ d f) :
    ∃ a h, V.mem a b ∧ V.app μ a = V.empty ∧
      (∀ z, V.mem z a ↔ V.mem z x ∧ ¬ EventuallyOff V f z) ∧
      V.Map h V.omega b ∧
      (∀ i, V.mem i V.omega → ∀ z, V.mem z (V.app h i) ↔ V.mem z x ∧
        ∀ n, V.mem n V.omega → ¬ V.mem n i → ¬ V.mem z (V.app f n)) ∧
      ∀ z, V.mem z a ↔ V.mem z x ∧ ¬ ∃ i, V.mem i V.omega ∧ V.mem z (V.app h i) := by
  obtain ⟨R,hR⟩ := V.relate V.omega b (push f (push b (push x (V.env V.omega))))
    (fun s => ∃ t, V.mem t (s 3) ∧ Segment V (s 2) (s 0) (s 5) t ∧
      Diff V.toSets (s 4) t (s 1)) (by unfold Segment Diff; int16410)
  obtain ⟨h,mh,sel⟩ := select hR (by
    intro i _
    obtain ⟨t,mt,sg⟩ := segment_event pr.1 mf i (fun _ h => h : V.sub V.omega V.omega)
    obtain ⟨u,du⟩ := difference V.laws x t
    exact ⟨u,pr.1.2.2.1 _ _ _ pr.1.2.1 mt du,t,mt,sg,du⟩)
  have read (i) (hi : V.mem i V.omega) (z) : V.mem z (V.app h i) ↔ V.mem z x ∧
        ∀ n, V.mem n V.omega → ¬ V.mem n i → ¬ V.mem z (V.app f n) := by
    obtain ⟨t,_,sg,df⟩ := sel i hi
    have g : Segment V f i V.omega t := sg
    have e : Diff V.toSets x t (V.app h i) := df
    rw [e z,(segment_iff mf (fun _ h => h : V.sub V.omega V.omega)).mp g z]
    simp only [not_exists,not_and]
  obtain ⟨u,mu,un⟩ := union_event (V := V) pr.1 mh
  obtain ⟨a,da⟩ := difference V.laws x u
  have ma := pr.1.2.2.1 _ _ _ pr.1.2.1 mu da
  have readA (z) := (da z).trans (and_congr_right fun _ => not_congr (un z))
  refine ⟨a,h,ma,?_,?_,mh,read,readA⟩
  · apply V.laws.ext
    intro z
    refine iff_of_false ?_ (V.laws.empty_spec _)
    intro l
    obtain ⟨A,B,ap,bp,rfl⟩ := read_pos ((pr.2.2.1 a ma).2.1 z l).1
    obtain ⟨t,mt,sg,df⟩ := sel _ B.num
    have sg' : Segment V f B.val V.omega t := sg
    have df' : Diff V.toSets x t (V.app h B.val) := df
    have sub : V.sub a t := by
      intro z m
      obtain ⟨mx,no⟩ := (readA z).mp m
      exact Classical.byContradiction fun nt => no ⟨_,B.num,(df' z).mpr ⟨mx,nt⟩⟩
    apply small_lower pr ma mt sub (tail_bound alg pr mf dy budget B.num sg')
    have lt : 1*B < A*dy.width B := by
      rw [one_mul]
      exact (dy.growth B).trans_le (by simpa using mul_le_mul_of_nonneg_right (ge_one ap) (N.nonneg (dy.width B)))
    exact (pr.2.2.1 _ ma).2.2 _ _ (positive N.one_pos (dy.pos B)) l
      ((frac_lt (A := 1) (C := A) (dy.pos B) bp).mpr lt)
  · intro z
    apply (readA z).trans
    exact and_congr_right fun mz => not_congr (exists_congr fun i =>
      and_congr_right fun hi => (read i hi z).trans (and_iff_right mz))

/-- The full-product generic avoids the limsup on the chosen factor. -/
theorem generic_eventually (alg : Algebra V j x b) (pr : Probability V.toSets x b μ)
    {s : V.obj} (ay : Algebra V s y c) (py : Probability V.toSets y c ν)
    (mr : Meas V.toSets x b y c r) (law : PushLaw V x b μ c r ν)
    (mf : V.Map f V.omega c) (dy : Dyadic V d) (budget : Budgeted V ν d f)
    {G : Set V.obj} (gen : Generic (randomOrder V.laws pr) G) :
    ∃ i l, V.mem i V.omega ∧ l ∈ G ∧ V.mem l b ∧
      ∀ z, V.mem z l → ∀ n, V.mem n V.omega → ¬ V.mem n i →
        ¬ V.mem (V.app r z) (V.app f n) := by
  obtain ⟨a,h,ma,za,_,mh,read,ra⟩ := null_limsup ay py mf dy budget
  obtain ⟨u,mu,pu⟩ := mr.2 _ ma
  obtain ⟨w,mw,pw⟩ := gather mr.1 mh (fun i hi => mr.2 _ (mh.2 _ hi).1)
  obtain ⟨v,_,un⟩ := union_event (V := V) pr.1 mw
  have df : Diff V.toSets x u v := by
    intro z
    rw [pu z,ra,un z]
    constructor
    · rintro ⟨i,hi,m⟩
      obtain ⟨hx,hh⟩ := (pw i hi z).mp m
      exact ⟨hx,fun bad => bad.2.2 ⟨i,hi,hh⟩⟩
    · rintro ⟨hx,no⟩
      obtain ⟨i,hi,m⟩ := (show ∃ i, V.mem i V.omega ∧ V.mem (V.app r z) (V.app h i) from Classical.byContradiction fun neg => no ⟨hx,(mr.1.2 _ hx).1,neg⟩)
      exact ⟨i,hi,(pw i hi z).mpr ⟨hx,m⟩⟩
  have hv : v ∈ G := (filter_complement V.laws pr gen mu df).mpr
    (fun hu => (show Positive V.toSets b μ u from gen.valid u hu).2
      ((law _ _ ma mu pu).symm.trans za))
  obtain ⟨i,hi,hw⟩ := (union_truth alg pr mw un gen).mp hv
  exact ⟨i,_,hi,hw,(mw.2 _ hi).1,fun z mz =>
    ((read i hi _).mp ((pw i hi z).mp mz).2).2⟩

end
end IU11122
