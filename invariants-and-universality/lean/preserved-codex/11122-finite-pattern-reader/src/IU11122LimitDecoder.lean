import IU11122SimpleLimit
set_option maxHeartbeats 8500000
set_option maxRecDepth 3400
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

variable {W U H I J Lc : V.obj}

/-- An internal interval and the fixed default 1/2. -/
theorem make_interval (V : ZFCModel.{0}) :
    ∃ I a, Interval V.toSets I ∧ V.mem a I ∧ Weight (1 : N V) (1+1) a := by
  obtain ⟨P,hP⟩ := V.cartesian V.omega V.omega
  obtain ⟨o,ho⟩ := low_set (1+1 : N V) (1+1)
  obtain ⟨a,ha⟩ := low_set (1 : N V) (1+1)
  obtain ⟨I,hI⟩ := V.cut (V.power P) (push o (V.env V.empty))
    (fun z => Cut V.toSets (z 0) ∧ z 0 ≠ z 2 ∧ V.sub (z 0) (z 1) ∧ z 0 ≠ z 1)
    (by repeat' first | apply dCut | apply D.equal | apply D.sub | apply D.neg | apply D.both)
  have code (x) : V.mem x I ↔ Cut V.toSets x ∧ x ≠ V.empty ∧ LT V.toSets x o :=
    (hI x).trans (and_iff_right_of_imp fun h => cut_bound hP h.1)
  have hp : (0 : N V) < 1+1 := next_pos _
  have lt : (1 : N V) < 1+1 := plus_incr _ N.one_pos
  refine ⟨I,a,⟨o,weight_unit hp ho,code⟩,(code a).mpr
    ⟨weight_cut hp ha,weight_pos N.one_pos hp ha,weight_mono lt.le hp ha ho,?_⟩,ha⟩
  have mem := (ho (frac 1 (1+1))).mpr ⟨positive N.one_pos hp,
    (frac_lt (A := 1) (C := 1+1) hp hp).mpr (times_lt lt hp)⟩
  intro eq
  have bad := (ha _).mp (eq.symm ▸ mem)
  exact lt_irrefl _ ((frac_lt (A := 1) (C := 1) hp hp).mp bad.2)

theorem interval_normalized (int : Interval V.toSets I) (norm : Normalized V x) :
    V.mem x I := by
  obtain ⟨o,ho,spec⟩ := int
  obtain ⟨cx,nx,w,hw,lt⟩ := norm
  have eq := V.laws.ext w o fun q => (hw q).trans (ho q).symm
  exact (spec _).mpr ⟨cx,nx,eq ▸ lt⟩

def CodedLimit (V : ZFCModel.{0}) (ω W x : V.obj) :=
  (∀ q, V.mem q x ↔ PosRat V.toSets q ∧ ∃ i, V.mem i ω ∧
    ∀ n, V.mem n ω → ¬ V.mem n i → ∃ w, V.atPair W n w ∧ RatLT V.toSets q w) ∧
  ∀ q, PosRat V.toSets q → ¬ V.mem q x → ∃ i, V.mem i ω ∧
    ∀ n, V.mem n ω → ¬ V.mem n i → ∃ w, V.atPair W n w ∧ RatLT V.toSets w q

theorem dCodedLimit (V : ZFCModel.{0}) (ω W x : Nat) :
    V.D (fun z => CodedLimit V (z ω) (z W) (z x)) := by
  unfold CodedLimit
  repeat' first | apply dRat | apply dLt | apply D.atom | apply D.atPair |
    apply D.both | apply D.iff | apply D.neg | apply D.imp | apply D.every | apply D.some

theorem coded_limit (mw : V.Map W V.omega b) :
    CodedLimit V V.omega W x ↔ CutLimit V W x := by
  have test (n) (hn : V.mem n V.omega) (P : V.obj → Prop) :
      (∃ w, V.atPair W n w ∧ P w) ↔ P (V.app W n) :=
    ⟨fun ⟨_,nw,p⟩ => (map_at mw nw).symm ▸ p,fun p => ⟨_,(mw.2 _ hn).2,p⟩⟩
  refine and_congr (forall_congr' fun q => iff_congr Iff.rfl (and_congr_right fun _ =>
    exists_congr fun i => and_congr_right fun _ => forall_congr' fun n =>
      forall_congr' fun hn => forall_congr' fun _ => test n hn (RatLT V.toSets q))) ?_
  exact forall_congr' fun q => forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun i => and_congr_right fun _ => forall_congr' fun n =>
      forall_congr' fun hn => forall_congr' fun _ => test n hn (fun w => RatLT V.toSets w q)

/-- The domain is the model's own space of sequences of pairs of
naturals. For any stream without a normalized lower-cut limit the
function returns the fixed half. -/
structure Decoder (V : ZFCModel.{0}) (b J I a Lc : V.obj) : Prop where
  pairs : V.Product V.omega V.omega b
  streams : ∀ w, V.mem w J ↔ V.Map w V.omega b
  interval : Interval V.toSets I
  half : Weight (1 : N V) (1+1) a
  map : V.Map Lc J I
  reads : ∀ w, V.mem w J → ∀ x, Normalized V x → CutLimit V w x → V.app Lc w = x
  fallback : ∀ w, V.mem w J → (¬ ∃ x, Normalized V x ∧ CutLimit V w x) → V.app Lc w = a

theorem make_decoder (V : ZFCModel.{0}) : ∃ b J I a Lc, Decoder V b J I a Lc := by
  obtain ⟨b,hb⟩ := V.cartesian V.omega V.omega
  obtain ⟨J,hJ⟩ := V.map_space V.omega b
  obtain ⟨I,a,int,ia,half⟩ := make_interval V
  obtain ⟨R,hR⟩ := V.relate J I (push V.omega (push I (V.env a)))
    (fun z => CodedLimit V (z 2) (z 0) (z 1) ∨ (z 1 = z 4 ∧
      ¬ ∃ x, V.mem x (z 3) ∧ CodedLimit V (z 2) (z 0) x))
    (by repeat' first | apply dCodedLimit | apply D.atom | apply D.equal | apply D.both |
          apply D.either | apply D.neg | apply D.some)
  obtain ⟨Lc,mL,sel⟩ := select hR (by
    intro w _
    by_cases ex : ∃ x, V.mem x I ∧ CodedLimit V V.omega w x
    · obtain ⟨x,m,h⟩ := ex
      exact ⟨x,m,.inl h⟩
    exact ⟨a,ia,.inr ⟨rfl,ex⟩⟩)
  refine ⟨b,J,I,a,Lc,hb,hJ,int,half,mL,?_,?_⟩
  · intro w hw x norm lim
    have h := (coded_limit ((hJ w).mp hw)).mpr lim
    rcases sel w hw with read|⟨_,no⟩
    · exact V.laws.ext _ _ fun q => (read.1 q).trans (h.1 q).symm
    exact (no ⟨x,interval_normalized int norm,h⟩).elim
  intro w hw no
  rcases sel w hw with read|⟨eq,_⟩
  · exact (no ⟨_,normalized_interval int (mL.2 _ hw).1,
      (coded_limit ((hJ w).mp hw)).mp read⟩).elim
  exact eq

theorem Decoder.accepts {F : V.obj} (dc : Decoder V b J I a Lc)
    (ev : Eval V F d U H W) : V.mem W J := by
  obtain ⟨_,mw⟩ := ev.1
  refine (dc.streams W).mpr ⟨mw.1,?_⟩
  intro n hn
  obtain ⟨u,_,_,un,mn,_,eq⟩ := ev.2 _ hn
  exact ⟨(dc.pairs _).mpr ⟨u,_,un,mn,eq⟩,(mw.2 _ hn).2⟩

end
end IU11122
