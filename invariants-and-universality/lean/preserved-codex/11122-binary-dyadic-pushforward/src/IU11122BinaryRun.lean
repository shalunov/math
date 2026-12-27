import IU11122RealGraphReader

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

/-- The one row of the singleton product is indexed by the empty set. -/
def Dig (V : ZFCModel.{0}) (x i : V.obj) :=
  ∃ j, j = V.ordered V.empty i ∧ V.atPair x j V.one

theorem dDig (V : ZFCModel.{0}) (x i : Nat) :
    V.D (fun z => Dig V (z x) (z i)) := by
  unfold Dig
  apply D.some
  apply D.both
  · exact lifteq (tIndex V 0) (tOrdered (tEmpty V) (tIndex V (i+1)))
  · exact liftatPair (tIndex V (x+1)) (tIndex V 0) (tOne V)

def TwoStep (V : ZFCModel.{0}) (b i a c : V.obj) :=
  ∃ u, NatAdd V.toSets a a u ∧
    ((Dig V b i ∧ c = V.succ u) ∨ (¬ Dig V b i ∧ c = u))

theorem dTwoStep (V : ZFCModel.{0}) (b i a c : Nat) :
    V.D (fun z => TwoStep V (z b) (z i) (z a) (z c)) := by
  unfold TwoStep
  repeat' first | apply codeNatAdd | apply D.succEq | apply D.equal | apply dDig |
    apply D.both | apply D.either | apply D.some | apply D.neg

theorem two_on (b : V.obj) (i a : N V) (h : Dig V b i.val) :
    TwoStep V b i.val a.val (a+a+1).val :=
  ⟨_,plus_spec a a,.inl ⟨h,next_val _⟩⟩

theorem two_off (b : V.obj) (i a : N V) (h : ¬ Dig V b i.val) :
    TwoStep V b i.val a.val (a+a).val :=
  ⟨_,plus_spec a a,.inr ⟨h,rfl⟩⟩

def Path2 (V : ZFCModel.{0}) (ω nul one' b f : V.obj) :=
  V.Map f ω ω ∧ V.atPair f nul one' ∧
    ∀ i, V.mem i ω → ∃ j a c, j = V.succ i ∧ V.atPair f i a ∧ V.atPair f j c ∧ TwoStep V b i a c

theorem dPath2 (V : ZFCModel.{0}) (ω nul one' b f : Nat) :
    V.D (fun z => Path2 V (z ω) (z nul) (z one') (z b) (z f)) := by
  unfold Path2
  repeat' first | apply dTwoStep | apply D.graph | apply D.succEq | apply D.atPair |
    apply D.atom | apply D.both | apply D.imp | apply D.every | apply D.some

def BinaryRun (V : ZFCModel.{0}) (b f : V.obj) := Path2 V V.omega V.empty V.empty b f

def Advance2 (V : ZFCModel.{0}) (b x y : V.obj) :=
  ∃ i j a c, x = V.ordered i a ∧ y = V.ordered j c ∧ j = V.succ i ∧ TwoStep V b i a c

theorem binary_run (V : ZFCModel.{0}) (b : V.obj) : ∃ f, BinaryRun V b f := by
  obtain ⟨J,jp⟩ := V.cartesian V.omega V.omega
  obtain ⟨R,hR⟩ := V.relate J J (V.env b) (fun z => Advance2 V (z 2) (z 0) (z 1))
    (by unfold Advance2; repeat' first | apply dTwoStep | apply D.some | apply D.both | apply D.orderedEq | apply D.succEq)
  obtain ⟨g,mg,sel⟩ := select hR (by
    intro x mx
    obtain ⟨i,a,mi,ma,rfl⟩ := (jp _).mp mx
    let I : N V := ⟨i,mi⟩
    let A : N V := ⟨a,ma⟩
    have ms := V.laws.infinity.1.2 _ mi
    by_cases h : Dig V b i
    · exact ⟨_,(jp _).mpr ⟨_,_,ms,(A+A+1).num,rfl⟩,_,_,_,_,rfl,rfl,rfl,two_on b I A h⟩
    exact ⟨_,(jp _).mpr ⟨_,_,ms,(A+A).num,rfl⟩,_,_,_,_,rfl,rfl,rfl,two_off b I A h⟩)
  have start := (jp _).mpr ⟨_,_,V.laws.infinity.1.1,(0 : N V).num,rfl⟩
  obtain ⟨u,mu,run⟩ := V.iterate mg start
  have step (i a : V.obj) (e : V.atPair u i (V.ordered i a)) :
      ∃ c, V.atPair u (V.succ i) (V.ordered (V.succ i) c) ∧ TwoStep V b i a c := by
    have m := (pair_domain mu e).2
    obtain ⟨i',j,a',c,eq,ey,rfl,st⟩ := sel _ m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    have ee := run.2 _ _ _ _ e (mg.2 _ m).2 rfl
    change V.app g (V.ordered i a) = _ at ey
    rw [ey] at ee
    exact ⟨_,ee,st⟩
  have ind := V.induct (V.env u) (fun z => ∃ x a, V.atPair (z 1) (z 0) x ∧
    x = V.ordered (z 0) a) (by int16410)
  have alln : ∀ i, V.mem i V.omega → ∃ x a, V.atPair u i x ∧ x = V.ordered i a := by
    apply ind
    · exact ⟨_,_,run.1,rfl⟩
    rintro i _ ⟨_,a,h,rfl⟩
    obtain ⟨_,e,_⟩ := step i a h
    exact ⟨_,_,e,rfl⟩
  obtain ⟨T,hT⟩ := V.relate V.omega V.omega (V.env u) (fun z =>
    ∃ x, V.atPair (z 2) (z 0) x ∧ x = V.ordered (z 0) (z 1)) (by int16410)
  obtain ⟨f,mf,hf⟩ := select hT (by
    intro i mi
    obtain ⟨_,a,e,rfl⟩ := alln i mi
    obtain ⟨_,_,_,ma,eq⟩ := (jp _).mp (pair_domain mu e).2
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact ⟨_,ma,_,e,rfl⟩)
  have key (i) (mi : V.mem i V.omega) : V.atPair u i (V.ordered i (V.app f i)) := by
    obtain ⟨v,e,eq⟩ := hf _ mi
    exact eq ▸ e
  have proj (i a) (e : V.atPair u i (V.ordered i a)) : V.atPair f i a := by
    have mi := (pair_domain mu e).1
    have eq := (ordered_inj (M := V) ((map_at mu (key i mi)).symm.trans (map_at mu e))).2
    exact eq ▸ (mf.2 _ mi).2
  refine ⟨f,mf,proj _ _ run.1,?_⟩
  intro i mi
  obtain ⟨c,ec,st⟩ := step _ _ (key i mi)
  exact ⟨_,_,_,rfl,(mf.2 _ mi).2,proj _ _ ec,st⟩


def digitNum (hf : BinaryRun V x f) (i : N V) : N V := ⟨V.app f i.val,(hf.1.2 _ i.num).1⟩

theorem digit_start (hf : BinaryRun V x f) : digitNum hf 0 = 0 := N.ext (map_at hf.1 hf.2.1)

theorem digit_step (hf : BinaryRun V x f) (i : N V) :
    (Dig V x i.val ∧ digitNum hf (i+1) = digitNum hf i + digitNum hf i + 1) ∨
    (¬ Dig V x i.val ∧ digitNum hf (i+1) = digitNum hf i + digitNum hf i) := by
  obtain ⟨_,a,c,rfl,e,u,t⟩ := hf.2.2 _ i.num
  rw [← map_at hf.1 e, ← map_at hf.1 u, ← next_val i] at t
  obtain ⟨v,h,k⟩ := t
  obtain rfl := (add_iff (A := digitNum hf i) (B := digitNum hf i)).mp h
  rcases k with ⟨m,eq⟩|⟨m,eq⟩
  · exact .inl ⟨m,N.ext (eq.trans (next_val _).symm)⟩
  exact .inr ⟨m,N.ext eq⟩

end
end IU11122
