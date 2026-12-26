import IU4102AddressLimitRoster
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- The fixed physical layout, separated from any diagram values. The
actual parent bank stores raw slot numbers, never quotient witnesses.
Word banks read actual finite word graphs at the scheduled ranks. -/
structure RawAddressLayout (w a L W P : V) : Prop where
  parents : fam P (fun i => i ∈ a ∧ ∃ j, succ j i)
  plan : ∀ i j q, val P i q → succ j i → ParentPlan w j q
  words : ∀ i, i ∈ a → lim i → PhysicalWordBank w L i W
  omegaSlots : ∀ i, i ∈ a → lim i → ∀ n, LadderDomain L i n ↔ n ∈ w

/-- Literal raw payloads in the physical slot indexing: binary reals,
subsets of the preceding roster, and branches in ω^ω. -/
structure RawAddressData (w a D : V) : Prop where
  family : fam D (el a)
  base : ∀ i f, val D i f → void i → graph f (el w) (fun x => graph x (el w) Bits)
  successor : ∀ i j f, val D i f → succ j i → graph f (el w) (fun S => sub S w)
  limit : ∀ i f, val D i f → lim i → graph f (el w) (fun p => maps p w w)

def RawSuccessorAt (w C A G K M P D i j R f : V) : Prop :=
  ∃ p masks prev g h d, val P i p ∧ val D i masks ∧ val R j prev ∧
    val G j g ∧ val K j h ∧ val A j d ∧
    AddressedRoster w C i j M p R masks prev g h d f

def rawSuccessorAtF (w C A G K M P D i j R f : Nat) : F :=
  ex (ex (ex (ex (ex (ex (both (valF (P+6) (i+6) 5) <|
    both (valF (D+6) (i+6) 4) <| both (valF (R+6) (j+6) 3) <|
    both (valF (G+6) (j+6) 2) <| both (valF (K+6) (j+6) 1) <|
    both (valF (A+6) (j+6) 0) <|
    addressedRosterF (w+6) (C+6) (i+6) (j+6) (M+6) 5 (R+6) 4 3 2 1 0 (f+6)))))))

theorem rawSuccessorAtS (s : Nat → V) (w C A G K M P D i j R f : Nat) :
    sat (rawSuccessorAtF w C A G K M P D i j R f) s ↔ RawSuccessorAt
      (s w) (s C) (s A) (s G) (s K) (s M) (s P) (s D) (s i) (s j) (s R) (s f) := by
  simp only [rawSuccessorAtF,RawSuccessorAt,exS,andS,valS,addressedRosterS,push]

def AddressStep (w C a L W A G K M P D i R f : V) : Prop :=
  (i = a ∧ ∃ d, val A i d ∧ ConstantRead w d f) ∨
  (i ∈ a ∧ ((void i ∧ val D i f) ∨
    (∃ j, succ j i ∧ RawSuccessorAt w C A G K M P D i j R f) ∨
    (lim i ∧ ∃ p, val D i p ∧ AddressLimitRoster w C L W R i p f)))

def addressStepF (w C a L W A G K M P D i R f : Nat) : F :=
  alt (both (.eq i a) (ex (both (valF (A+1) (i+1) 0) (constantReadF (w+1) 0 (f+1)))))
    (both (.mem i a) (alt (both (voidF i) (valF D i f))
      (alt (ex (both (succF 0 (i+1)) (rawSuccessorAtF (w+1) (C+1) (A+1) (G+1) (K+1)
        (M+1) (P+1) (D+1) (i+1) 0 (R+1) (f+1))))
        (both (limF i) (ex (both (valF (D+1) (i+1) 0)
          (addressLimitRosterF (w+1) (C+1) (L+1) (W+1) (R+1) (i+1) 0 (f+1))))))))

theorem addressStepS (s : Nat → V) (w C a L W A G K M P D i R f : Nat) :
    sat (addressStepF w C a L W A G K M P D i R f) s ↔
      AddressStep (s w) (s C) (s a) (s L) (s W) (s A) (s G) (s K) (s M) (s P) (s D)
        (s i) (s R) (s f) := by
  simp only [addressStepF,AddressStep,exS,andS,orS,sat,valS,constantReadS,voidS,
    succS,rawSuccessorAtS,limS,addressLimitRosterS,push]

def addressProgram : F := addressStepF 3 4 5 6 7 8 9 10 11 12 13 1 2 0

def addressEnvironment (w C a L W A G K M P D : V) : Nat → V :=
  push w (push C (push a (push L (push W (push A (push G (push K (push M (push P fun _ => D)))))))))

theorem addressProgramRead (w C a L W A G K M P D i R f : V) :
    FuncStep addressProgram (addressEnvironment w C a L W A G K M P D) i R f ↔
      AddressStep w C a L W A G K M P D i R f := by
  simp only [addressProgram,addressEnvironment,FuncStep,addressStepS,push]

theorem addressStepTotal (H : ZF V) {w a L C E Q W A G K M P D : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (t : tower w a L C E Q)
    (lay : RawAddressLayout w a L W P) (raw : RawAddressData w a D)
    (hA : fam A (fun j => le j a)) (typeA : ∀ j x, val A j x → row C j x)
    (hG : fam G (fun j => le j a)) (hK : fam K (fun j => le j a))
    (tags : ∀ j g h, val G j g → val K j h → BinaryRankTags C E j g h)
    (hM : fam M (LiftRecord C a))
    (eM : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z) :
    ∀ i R, le i a → fam R (el i) → (∀ j f, val R j f → RankedRoster w C j f) →
      ∃ f, RankedRoster w C i f ∧ ∀ z, AddressStep w C a L W A G K M P D i R z ↔ z = f := by
  intro i R ia hR good
  rcases ia with ia|ia
  · obtain ⟨data,vd⟩ := total raw.family ia
    by_cases zi : void i
    · have ro : RankedRoster w C i data := retype (raw.base i data vd zi)
        (by intro n x nx; exact (zeroCode t (.inl ia) zi).mpr (typed (raw.base i data vd zi) nx).2)
      refine ⟨data,ro,fun z => ⟨?_,fun e => .inr ⟨ia,.inl ⟨zi,e.symm ▸ vd⟩⟩⟩⟩
      rintro (⟨e,_⟩|⟨_,⟨_,zf⟩|⟨j,s,_⟩|⟨l,_⟩⟩)
      · exact (noSelfMem H a (e ▸ ia)).elim
      · exact unique raw.family zf vd
      · exact (zi j ((s j).mpr (.inr rfl))).elim
      · exact (l.1 zi).elim
    by_cases s : ∃ j, succ j i
    · obtain ⟨j,sj⟩ := s
      have ji := (sj j).mpr (.inr rfl)
      have ja : le j a := .inl (ha.1 i ia j ji)
      obtain ⟨p,ip⟩ := total lay.parents (x := i) ⟨ia,j,sj⟩
      obtain ⟨r,rr⟩ := total hR ji
      obtain ⟨g,jg⟩ := total hG ja
      obtain ⟨h,jh⟩ := total hK ja
      obtain ⟨d,jd⟩ := total hA ja
      obtain ⟨f,fe⟩ := actualAddressedRoster H hw ha lad t hA typeA hM eM
        (.inl ia) sj (lay.plan i j p ip sj) hR good (raw.successor i j data vd sj)
        (good j r rr) (tags j g h jg jh) (typeA j d jd)
      refine ⟨f,((fe f).mpr rfl).1,fun z => ⟨?_,fun e => .inr
        ⟨ia,.inr (.inl ⟨j,sj,p,data,r,g,h,d,ip,vd,rr,jg,jh,jd,(fe z).mpr e⟩)⟩⟩⟩
      rintro (⟨e,_⟩|⟨_,⟨z',_⟩|⟨k,sk,p',data',r',g',h',d',ip',vd',rr',jg',jh',jd',ro⟩|⟨l,_⟩⟩)
      · exact (noSelfMem H a (e ▸ ia)).elim
      · exact (zi z').elim
      · have kj := succUniq H sk sj
        subst k
        have ep := unique lay.parents ip' ip
        have ed := unique raw.family vd' vd
        have er := unique hR rr' rr
        have eg := unique hG jg' jg
        have eh := unique hK jh' jh
        have ea := unique hA jd' jd
        subst p'; subst data'; subst r'; subst g'; subst h'; subst d'
        exact (fe z).mp ro
      · exact (l.2 ⟨j,sj⟩).elim
    · have li : lim i := ⟨zi,s⟩
      obtain ⟨f,fe⟩ := actualAddressLimitRoster H hw lad t (.inl ia) li hR good
        (lay.words i ia li) (lay.omegaSlots i ia li) (raw.limit i data vd li)
      refine ⟨f,((fe f).mpr rfl).1,fun z => ⟨?_,fun e => .inr
        ⟨ia,.inr (.inr ⟨li,data,vd,(fe z).mpr e⟩)⟩⟩⟩
      rintro (⟨e,_⟩|⟨_,⟨z',_⟩|⟨j,sj,_⟩|⟨_,p,kp,ro⟩⟩)
      · exact (noSelfMem H a (e ▸ ia)).elim
      · exact (zi z').elim
      · exact (s ⟨j,sj⟩).elim
      · exact (fe z).mp ((unique raw.family kp vd) ▸ ro)
  · subst i
    obtain ⟨d,jd⟩ := total hA (show le a a from .inr rfl)
    obtain ⟨f,fe⟩ := constantReadExists H w d
    refine ⟨f,constantReadType ((fe f).mpr rfl) (typeA a d jd),fun z =>
      ⟨?_,fun e => .inl ⟨rfl,d,jd,(fe z).mpr e⟩⟩⟩
    rintro (⟨_,d',jd',e⟩|⟨no,_⟩)
    · exact (fe z).mp ((unique hA jd' jd) ▸ e)
    · exact (noSelfMem H a no).elim

/-- One actual internally coded evaluator for all rosters below the
given height. The entire address plan and raw payload are fixed; there
is no chosen quotient representative and no choice of rankwise proofs. -/
theorem actualRawAddressEvaluation (H : ZF V) {w a L C E Q W P D : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (t : tower w a L C E Q)
    (lay : RawAddressLayout w a L W P) (raw : RawAddressData w a D) :
    ∃ A G K M J,
      RecGraph (typedStageProgram addressProgram) (addressEnvironment w C a L W A G K M P D) a J ∧
      (∀ i f, val J i f → RankedRoster w C i f) ∧
      (∀ i f, i ∈ a → val J i f → ∃ R, past J i R ∧ AddressStep w C a L W A G K M P D i R f) := by
  obtain ⟨A,hA,typeA⟩ := occupiedBank H hw ha lad t
  obtain ⟨G,K,hG,hK,tags⟩ := actualBinaryTagBanks H hw ha t lad
  obtain ⟨M,hM,eM⟩ := uniformCodeLiftBank (C := C) H hw ha lad hA
  obtain ⟨J,hJ,types⟩ := typedRosterRecursion H ha addressProgram
    (addressEnvironment w C a L W A G K M P D) (by
      intro i R ia hR good
      obtain ⟨f,gf,ef⟩ := addressStepTotal H hw ha lad t lay raw hA typeA hG hK tags hM eM
        i R ia hR good
      exact ⟨f,gf,fun z => (addressProgramRead w C a L W A G K M P D i R z).trans (ef z)⟩)
  exact ⟨A,G,K,M,J,hJ,types,fun i f ia hf => by
    obtain ⟨R,r,e⟩ := hJ.2 i f ia hf
    exact ⟨R,r,(addressProgramRead w C a L W A G K M P D i R f).mp
      ((typedStageRead _ _ _ _ _).mp e).2⟩⟩

end IU4102.Native
