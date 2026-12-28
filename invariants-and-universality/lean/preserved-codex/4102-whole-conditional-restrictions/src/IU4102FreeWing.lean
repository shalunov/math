import IU4102ExtraClasses
import IU4102PrivatePatch
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o e N X p k i j l c c₃ p₂ q₂ e₂ f r t D Z U A A' D' m n d : V}
variable {priv₀ local₀ : Prop}

/-- Read all private columns and all representative rows of the two
successor ranks directly from the physical generator. -/
def FreeWing (i j c r f t D A : V) : Prop :=
  (∀ m n, (¬ Incident c n ∨ Incident r m) → (LinkBit D i m n ↔ LinkBit A i m n)) ∧
  (∀ m n, (¬ Incident f n ∨ Incident t m) → (LinkBit D j m n ↔ LinkBit A j m n))

def freeWingRowF (i c r D A : Nat) : F :=
  .all (.all (.imp (alt (.imp (incidentF (c+2) 0) .bot) (incidentF (r+2) 1))
    (iffF (linkBitF (D+2) (i+2) 1 0) (linkBitF (A+2) (i+2) 1 0))))

def freeWingF (i j c r f t D A : Nat) : F :=
  both (freeWingRowF i c r D A) (freeWingRowF j f t D A)

theorem freeWingS (s : Nat → V) (i j c r f t D A : Nat) :
    sat (freeWingF i j c r f t D A) s ↔
      FreeWing (s i) (s j) (s c) (s r) (s f) (s t) (s D) (s A) := by
  simp only [freeWingF,freeWingRowF,FreeWing,sat,andS,orS,iffS,incidentS,linkBitS,Not,push]

theorem RawAddressData.linkIndices (raw : RawAddressData w a D)
    (ki : succ k i) (bit : LinkBit D i m n) : m ∈ w ∧ n ∈ w := by
  obtain ⟨x,⟨g,ig,mx⟩,nx⟩ := bit
  have ok := typed (raw.successor _ _ _ ig ki) mx
  exact ⟨ok.1,ok.2 _ nx⟩

theorem CopiesAt.freeRow (ki : succ k i) (raw : RawAddressData w a D)
    (cl : ClassLabels w a L W i p priv₀) (rp : Representatives w a L W i p r)
    (copy : CopiesAt w a D i c p r A) :
    ∀ m n, (¬ Incident c n ∨ Incident r m) → (LinkBit D i m n ↔ LinkBit A i m n) := by
  intro m n free
  by_cases ok : m ∈ w ∧ n ∈ w
  · rcases free with h|⟨b,bm⟩
    · exact copy.privateBit ok.1 ok.2 h
    exact copy.representative cl rp bm ok.2
  exact iff_of_false (fun bit => ok (raw.linkIndices ki bit))
    (fun bit => ok (copy.1.linkIndices ki bit))

theorem CopiesAt.freeWing (H : ZF V) (ki : succ k i) (ij : succ i j)
    (side : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (rp : Representatives w a L W i p₂ r) (tp : Representatives w a L W j e₂ t)
    (raw : RawAddressData w a D)
    (first : CopiesAt w a D i c₃ p₂ r U) (second : CopiesAt w a U j f e₂ t A) :
    FreeWing i j c₃ r f t D A := by
  have ne : i ≠ j := by intro eq; subst j; exact noSelfMem H _ (succMem ij)
  exact ⟨fun m n free => (first.freeRow ki raw side.classes rp m n free).trans
    (second.elsewhere ne m n),fun m n free => (first.elsewhere ne.symm m n).trans
    (second.freeRow ij first.1 side.extra tp m n free)⟩

/-- The chosen section of each class determines the copied links even
when the underlying diagrams do not have the same inactive rows. -/
theorem PairSide.freeWing (H : ZF V) (ki : succ k i) (ij : succ i j)
    (side : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (rp : Representatives w a L W i p₂ r) (tp : Representatives w a L W j e₂ t)
    (fi : FibreInjection w a L W i f)
    (desc : ∀ u m, val f u m ↔ ∃ b, val q₂ u b ∧ val r b m)
    (raw : RawAddressData w a D) :
    ∃ A, RawAddressData w a A ∧ FreeWing i j c₃ r f t D A ∧
      ClassBits A i c₃ p₂ ∧ ExtraBits A j p₂ q₂ e₂ ∧
      ∀ l, l ≠ i → l ≠ j → ∀ g, val D l g ↔ val A l g := by
  obtain ⟨U,first⟩ := copyAt H raw ki c₃ p₂ r
  obtain ⟨A,second⟩ := copyAt H first.1 ij f e₂ t
  have ne : i ≠ j := by intro eq; subst j; exact noSelfMem H _ (succMem ij)
  refine ⟨A,second.1,first.freeWing H ki ij side rp tp raw second,?_,second.extra side rp fi desc,
    fun l li lj g => (first.2.1 l li g).trans (second.2.1 l lj g)⟩
  intro m n b group' sh
  exact (second.elsewhere ne m b).symm.trans
    ((first.classes side.classes side.common.labels m n b group' sh).trans (second.elsewhere ne n b))

theorem FreeWing.after (H : ZF V) (ki : succ k i) (ij : succ i j)
    (rd : RawAddressData w a D) (rz : RawAddressData w a Z) (post : RawAfter a D Z k)
    (free : FreeWing i j c₃ r f t Z A) : FreeWing i j c₃ r f t D A := by
  have same (l : V) (kl : k ∈ l) : SameSplit l D Z := by
    by_cases la : l ∈ a
    · exact post _ la (asymm H kl)
    exact fun _ => iff_of_false (fun lg => la (typed rd.family lg).1)
      (fun lg => la (typed rz.family lg).1)
  exact ⟨fun m n h => ((same i (succMem ki)).links m n).trans (free.1 m n h),
    fun m n h => ((same j ((ij k).mpr (.inl (succMem ki)))).links m n).trans (free.2 m n h)⟩

/-- Choose the representatives before making any test. The two free
arrays in the prepared endpoint are read on the original input D. -/
theorem PairSide.preparedFree (H : ZF V) (ad : AD w) (num : PairNumbering w I z o)
    (trees : AddressTrees w a L W) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (ki : succ k i) (ij : succ i j) (jl : succ j l) (ia : i ∈ a)
    (side : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (rp : Representatives w a L W i p₂ r) (tp : Representatives w a L W j e₂ t)
    (fi : FibreInjection w a L W i f)
    (desc : ∀ u m, val f u m ↔ ∃ b, val q₂ u b ∧ val r b m) :
    ∃ T, RealTests w T ∧ ∀ x D Z, val p x D → Passes w T x → Z ∈ X → RawAfter a D Z k →
      ∃ U A, PreparedSide w a L W k i j l c₃ p₂ q₂ e₂ Z U A ∧ FreeWing i j c₃ r f t D A := by
  have hw := trees.nats
  have ha := trees.height
  obtain ⟨G,gg,first⟩ := fibreTrials H ad num trees bank chart ki ij ia fi
  have second : ∃ B, RealTests w B ∧ ∀ x D Z, val p x D → Passes w B x → RawAfter a D Z k →
      j ∈ a → FibreTrials w a L W j l t Z := by
    by_cases ja : j ∈ a
    · obtain ⟨B,gb,run⟩ := fibreTrials H ad num trees bank chart ij jl ja tp.1
      exact ⟨B,gb,fun x D Z xd px post _ => run x D Z xd px
        (fun u ua ui => post u ua (fun uk => ui ((ki u).mpr (.inl uk))))⟩
    exact ⟨G,gg,fun _ _ _ _ _ _ h' => (ja h').elim⟩
  obtain ⟨B,gb,run⟩ := second
  obtain ⟨T,gt,get⟩ := intersectTests H hw gg gb
  refine ⟨T,gt,?_⟩
  intro x D Z xd pass zx post
  obtain ⟨pa,pb⟩ := (get x).mp pass
  have rz := (chart.space Z).mp zx
  obtain ⟨U,cu⟩ := copyAt H rz ki c₃ p₂ r
  obtain ⟨A,cy⟩ := copyAt H cu.1 ij f e₂ t
  have free := cu.freeWing H ki ij side rp tp rz cy
  have low : i ≠ j := by intro eq; subst j; exact noSelfMem H i (succMem ij)
  have pre : RawBelow Z A k := by
    intro u uk v
    have ui := (ki u).mpr (.inl uk)
    have uj := (ij u).mpr (.inl ui)
    have ni : u ≠ i := by intro eq; subst u; exact noSelfMem H i ui
    have nj : u ≠ j := by intro eq; subst u; exact noSelfMem H j uj
    exact (cu.2.1 u ni v).trans (cy.2.1 u nj v)
  refine ⟨U,A,⟨cy.1,pre,?_,cy.extra side rp fi desc,
    cu.trials H hw ij side rp fi desc (first x D Z xd pa post),cy.elsewhere low,⟨t,tp,?_⟩,
    r,t,f,rp,tp,desc,cu,cy⟩,free.after H ki ij ((chart.space _).mp (typed chart.fn xd).2) rz post⟩
  · intro m n b group' sh
    exact (cy.elsewhere low m b).symm.trans
      ((cu.classes side.classes side.common.labels m n b group' sh).trans (cy.elsewhere low n b))
  intro ja
  exact cy.fibreTrials H hw jl side.extra tp ((run x D Z xd pb post ja).afterCopy H ha ja ij jl cu)

#print axioms freeWingS
#print axioms CopiesAt.freeWing
#print axioms PairSide.freeWing
#print axioms FreeWing.after
#print axioms PairSide.preparedFree
end IU4102.Native
