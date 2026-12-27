import IU11122JointReadout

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

/-- Recurrence on the model's naturals. The two offsets are 0 and 2. -/
def FourStep (V : ZFCModel.{0}) (b i a c : V.obj) :=
  ∃ u v, NatAdd V.toSets a a u ∧ NatAdd V.toSets u u v ∧
    ((V.mem i b ∧ ∃ y, y = V.succ v ∧ c = V.succ y) ∨ (¬ V.mem i b ∧ c = v))

theorem dFourStep (V : ZFCModel.{0}) (b i a c : Nat) :
    V.D (fun z => FourStep V (z b) (z i) (z a) (z c)) := by
  unfold FourStep
  repeat' first | apply codeNatAdd | apply D.succEq | apply D.equal | apply D.atom |
    apply D.both | apply D.either | apply D.some | apply D.neg

def quad (a : N V) := (a+a)+(a+a)

theorem four_on (b : V.obj) (i a : N V) (h : V.mem i.val b) :
    FourStep V b i.val a.val (quad a+1+1).val := by
  exact ⟨_,_,plus_spec a a,plus_spec (a+a) (a+a),.inl ⟨h,_,next_val (quad a),next_val _⟩⟩

theorem four_off (b : V.obj) (i a : N V) (h : ¬ V.mem i.val b) :
    FourStep V b i.val a.val (quad a).val :=
  ⟨_,_,plus_spec a a,plus_spec _ _,.inr ⟨h,rfl⟩⟩

theorem four_spec (s : FourStep V b i A₀.val B₀.val) :
    (V.mem i b ∧ B₀ = quad A₀+1+1) ∨ (¬ V.mem i b ∧ B₀ = quad A₀) := by
  obtain ⟨u,v,hu,hv,k⟩ := s
  obtain rfl := (add_iff (A := A₀) (B := A₀)).mp hu
  have eq : v = (quad A₀).val := (add_iff (A := A₀+A₀) (B := A₀+A₀)).mp hv
  subst v
  rcases k with ⟨h,y,rfl,eq⟩|⟨h,eq⟩
  · refine .inl ⟨h,N.ext ?_⟩
    rw [next_val,next_val,eq]
  exact .inr ⟨h,N.ext eq⟩

def Path4 (V : ZFCModel.{0}) (ω nul one' b f : V.obj) :=
  V.Map f ω ω ∧ V.atPair f nul one' ∧
    ∀ i, V.mem i ω → ∃ j a c, j = V.succ i ∧ V.atPair f i a ∧ V.atPair f j c ∧ FourStep V b i a c

theorem dPath4 (V : ZFCModel.{0}) (ω nul one' b f : Nat) :
    V.D (fun z => Path4 V (z ω) (z nul) (z one') (z b) (z f)) := by
  unfold Path4
  repeat' first | apply dFourStep | apply D.graph | apply D.succEq | apply D.atPair |
    apply D.atom | apply D.both | apply D.imp | apply D.every | apply D.some

def PathRun (V : ZFCModel.{0}) (b f : V.obj) := Path4 V V.omega V.empty V.one b f

def Advance (V : ZFCModel.{0}) (b x y : V.obj) :=
  ∃ i j a c, x = V.ordered i a ∧ y = V.ordered j c ∧ j = V.succ i ∧ FourStep V b i a c

theorem path_exists (V : ZFCModel.{0}) (b : V.obj) : ∃ f, PathRun V b f := by
  obtain ⟨J,jp⟩ := V.cartesian V.omega V.omega
  obtain ⟨R,hR⟩ := V.relate J J (V.env b) (fun z => Advance V (z 2) (z 0) (z 1))
    (by unfold Advance; repeat' first | apply dFourStep | apply D.some | apply D.both | apply D.orderedEq | apply D.succEq)
  obtain ⟨g,mg,sel⟩ := select hR (by
    intro x mx
    obtain ⟨i,a,mi,ma,rfl⟩ := (jp _).mp mx
    let I : N V := ⟨i,mi⟩
    let A : N V := ⟨a,ma⟩
    have ms := V.laws.infinity.1.2 _ mi
    by_cases h : V.mem i b
    · exact ⟨_,(jp _).mpr ⟨_,_,ms,(quad A+1+1).num,rfl⟩,_,_,_,_,rfl,rfl,rfl,four_on b I A h⟩
    exact ⟨_,(jp _).mpr ⟨_,_,ms,(quad A).num,rfl⟩,_,_,_,_,rfl,rfl,rfl,four_off b I A h⟩)
  have start := (jp _).mpr ⟨_,_,V.laws.infinity.1.1,(1 : N V).num,rfl⟩
  obtain ⟨u,mu,run⟩ := V.iterate mg start
  have step (i a : V.obj) (e : V.atPair u i (V.ordered i a)) :
      ∃ c, V.atPair u (V.succ i) (V.ordered (V.succ i) c) ∧ FourStep V b i a c := by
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

end
end IU11122
