import IU11122SignedBoundary

set_option maxHeartbeats 10000000
set_option maxRecDepth 3600
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

/-- The nonnegative cut of the negative part. If X is nonpositive,
it is the magnitude of X, with the strict upper boundary removed. -/
def NegativePart (V : ZFCModel.{0}) (x m : V.obj) :=
  ∀ q, V.mem q m ↔ PosRat V.toSets q ∧
    ∃ r, PosRat V.toSets r ∧ RatLT V.toSets q r ∧ ¬ V.mem (V.ordered V.one r) x

theorem make_negative_part (V : ZFCModel.{0}) (x : V.obj) : ∃ m, NegativePart V x m := by
  obtain ⟨Q,_,hQ,_,_⟩ := ratio_codes V
  obtain ⟨m,hm⟩ := V.cut Q (push V.one (V.env x)) (fun z =>
    ∃ r, PosRat V.toSets r ∧ RatLT V.toSets (z 0) r ∧ ¬ V.atPair (z 2) (z 1) r)
    (by repeat' first | apply dRat | apply dLt | apply D.atPair | apply D.both |
          apply D.neg | apply D.some)
  exact ⟨m,fun q => (hm q).trans (and_congr (hQ q) Iff.rfl)⟩

theorem minus_signed (p : PosRat V.toSets q) : SignedQ V (V.ordered V.one q) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := read_pos p
  exact sign_minus ha hb

theorem minus_lower (cx : SignedCut V x)
    (pr : PosRat V.toSets r) (lt : RatLT V.toSets q r)
    (m : V.mem (V.ordered V.one q) x) : V.mem (V.ordered V.one r) x :=
  cx.2.2.2 _ _ (minus_signed pr) m ⟨r,q,.inr (.inr ⟨rfl,rfl,lt⟩)⟩

theorem minus_bound (cx : SignedCut V x) :
    ∃ q, PosRat V.toSets q ∧ V.mem (V.ordered V.one q) x := by
  obtain ⟨s,m⟩ := cx.1
  obtain ⟨a,b,hb,rfl|⟨ha,rfl⟩⟩ := (cx.2.2.1 _ m).1
  · exact ⟨_,positive N.one_pos N.one_pos,
      cx.2.2.2 _ _ (sign_minus N.one_pos N.one_pos) m (lt_mp _ _ _ _)⟩
  exact ⟨_,positive ha hb,m⟩

theorem minus_rounded (cx : SignedCut V x) (pr : PosRat V.toSets r)
    (m : V.mem (V.ordered V.one r) x) :
    ∃ q, PosRat V.toSets q ∧ RatLT V.toSets q r ∧ V.mem (V.ordered V.one q) x := by
  obtain ⟨a,b,ha,hb,rfl⟩ := read_pos pr
  obtain ⟨_,t,mt,lt⟩ := cx.2.2.1 _ m
  obtain ⟨c,d,hd,rfl|⟨hc,rfl⟩⟩ := (cx.2.2.1 _ mt).1
  · have hp := double_pos hb
    have l := times_lt (plus_incr b hb) ha
    rw [mul_comm b a,mul_comm (b+b) a] at l
    exact ⟨_,positive ha hp,(frac_lt hp hb).mpr l,
      cx.2.2.2 _ _ (sign_minus ha hp) mt (lt_mp _ _ _ _)⟩
  exact ⟨_,positive hc hd,(frac_lt hd hb).mpr ((lt_mm hb hd).mp lt),mt⟩

theorem negative_exclusion (cx : SignedCut V x) (mag : NegativePart V x y)
    (m : V.mem (V.ordered V.one q) x) :
    ¬ V.mem q y := by
  intro my
  obtain ⟨_,_,pr,lt,n⟩ := (mag q).mp my
  exact n (minus_lower cx pr lt m)

theorem negative_cut (cx : SignedCut V x) (mag : NegativePart V x y) :
    Cut V.toSets y := by
  obtain ⟨q,pq,m⟩ := minus_bound cx
  refine ⟨⟨q,pq,negative_exclusion cx mag m⟩,?_,?_⟩
  · intro a ma
    obtain ⟨pa,r,pr,lt,n⟩ := (mag _).mp ma
    obtain ⟨s,ps,l,k⟩ := rate_between pa pr lt
    exact ⟨pa,s,(mag _).mpr ⟨ps,r,pr,k,n⟩,l⟩
  intro a b pa mb lt
  obtain ⟨pb,r,pr,k,n⟩ := (mag _).mp mb
  exact (mag _).mpr ⟨pa,r,pr,rate_trans pa pb pr lt k,n⟩

/-- For a positive magnitude threshold r, -r lies strictly below the
signed value iff its negative part misses some *smaller* positive ratio.
Nonmembership of r itself would include equality. -/
theorem negative_strict (cx : SignedCut V x) (mag : NegativePart V x y)
    (pr : PosRat V.toSets r) :
    V.mem (V.ordered V.one r) x ↔
      ∃ q, PosRat V.toSets q ∧ RatLT V.toSets q r ∧ ¬ V.mem q y := by
  constructor
  · intro m
    obtain ⟨q,pq,lt,mq⟩ := minus_rounded cx pr m
    exact ⟨_,pq,lt,negative_exclusion cx mag mq⟩
  rintro ⟨q,pq,lt,n⟩
  exact Classical.byContradiction fun nr => n ((mag _).mpr ⟨pq,r,pr,lt,nr⟩)

theorem phi_negative (cx : SignedCut V x) (ph : Phi V x y)
    (mag : NegativePart V x z) (ha : 0 < A) (hk : 0 < K) :
    V.mem (frac A (A+(A+K))) y ↔
    ∃ q, PosRat V.toSets q ∧ RatLT V.toSets q (frac K (A+A)) ∧ ¬ V.mem q z :=
  (phi_test cx ph (inverse_minus ha hk)).trans
    (negative_strict cx mag (positive hk (double_pos ha)))

theorem phi_nonnegative (cx : SignedCut V x) (ph : Phi V x y)
    (hc : 0 < C) (k : N V) :
    V.mem (frac (C+k) ((C+k)+C)) y ↔ V.mem (plusQ k (C+C)) x :=
  phi_test cx ph (inverse_plus hc k)

end
end IU11122
