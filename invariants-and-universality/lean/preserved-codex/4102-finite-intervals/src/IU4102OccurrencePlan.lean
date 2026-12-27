import IU4102CanonicalRecords
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def PlanSection (path : Bool) (w L z D T R : V) : Prop :=
  fam R (el D) ∧ ∀ i f, val R i f ↔ i ∈ D ∧
    (if path then DigitRow w L T z i f else val T i f)

def planSectionF (path : Bool) (w L z D T R : Nat) : F :=
  both (rankFamF D R) <| .all <| .all <| iffF (valF (R+2) 1 0)
    (both (.mem 1 (D+2))
      (if path then digitRowF (w+2) (L+2) (T+2) (z+2) 1 0 else valF (T+2) 1 0))

theorem planSectionS (s : Nat → V) (path : Bool) (w L z D T R : Nat) :
    sat (planSectionF path w L z D T R) s ↔
    PlanSection path (s w) (s L) (s z) (s D) (s T) (s R) := by
  cases path <;> simp only [planSectionF,PlanSection,andS,rankFamS,sat,iffS,valS,
    digitRowS,push,↓reduceIte,Bool.false_eq_true]

theorem planSectionUnique (H : ZF V) {w a L C z D T : V}
    (path : Bool) (hw : omega w) (zw : z ∈ w) (da : sub D a)
    (gT : fam T (el a)) (types : ∀ i f, val T i f → RankedRoster w C i f) :
    ∃ R, ∀ S, PlanSection path w L z D T S ↔ S = R := by
  have uniq (R : V) (r : PlanSection path w L z D T R) :
      ∀ S, PlanSection path w L z D T S ↔ S = R :=
    fun S => ⟨fun s => graphValUnique H s.1 r.1 fun i f => (s.2 i f).trans (r.2 i f).symm,
      fun h => h.symm ▸ r⟩
  cases path
  · obtain ⟨R,gR,eR⟩ := restrictGraph (C := el D) (D := fun _ => True) H gT
      ⟨D,fun _ => Iff.rfl⟩ da (fun _ _ _ _ => trivial)
    exact ⟨R,uniq R ⟨gR,eR⟩⟩
  · obtain ⟨R,gR,eR⟩ := makeGraph (A := el D) (B := fun _ => True) H ⟨D,fun _ => Iff.rfl⟩
      (DigitRow w L T z)
      (ex (both (pairF 1 2 0) (digitRowF 3 4 5 6 2 0))) (push w (push L (push T fun _ => z)))
      (by intros; simp only [exS,andS,pairS,digitRowS,push]) (fun _ _ _ _ => trivial)
      (fun i id' => digitRowExists H hw zw gT types (da i id'))
    exact ⟨R,uniq R ⟨gR,eR⟩⟩

theorem sectionBank (H : ZF V) {w a L C z N D : V} (path : Bool) (hw : omega w)
    (zw : z ∈ w) (da : sub D a) (dom : internal (row C a)) (gn : fam N (row C a))
    (rows : ∀ x b, val N x b → ∃ I T, pair b I T ∧ fam T (el a) ∧
      ∀ i f, val T i f → RankedRoster w C i f) :
    ∃ G, fam G (row C a) ∧ ∀ x b I T R, val N x b → pair b I T → val G x R →
      PlanSection path w L z D T R := by
  obtain ⟨G,gG,eG⟩ := makeGraph (B := fun _ => True) H dom
    (fun x R => ∃ b I T, val N x b ∧ pair b I T ∧ PlanSection path w L z D T R)
    (ex <| both (pairF 1 2 0) <| ex <| ex <| ex <| both (valF 6 5 2)
      (both (pairF 2 1 0) (planSectionF path 7 8 9 10 0 3)))
    (push N (push w (push L (push z fun _ => D))))
    (by intros; simp only [exS,andS,pairS,valS,planSectionS,push]) (fun _ _ _ _ => trivial) (by
      intro x cx
      obtain ⟨b,xb⟩ := total gn cx
      obtain ⟨I,T,pr,gt,types⟩ := rows x b xb
      obtain ⟨R,e⟩ := planSectionUnique (L := L) H path hw zw da gt types
      refine ⟨R,fun S => ⟨?_,fun h => ⟨b,I,T,xb,pr,(e S).mpr h⟩⟩⟩
      rintro ⟨b',I',T',xb',pr',s⟩
      have eq := unique gn xb' xb
      subst b'
      exact (e S).mp ((pairInj pr' pr).2 ▸ s))
  refine ⟨G,gG,?_⟩
  intro x b I T R xb pr xr
  obtain ⟨_,b',I',T',xb',pr',s⟩ := (eG x R).mp xr
  have eq := unique gn xb' xb
  subst b'
  exact (pairInj pr' pr).2 ▸ s

structure OccurrencePlan (w a L C z T Base Sym Paths : V) : Prop where
  typed : LogicalAddressPlan w a C Base Sym Paths
  zero : ∀ i f, val Base i f ↔ (i ∈ a ∧ void i) ∧ val T i f
  step : ∀ i f, val Sym i f ↔ (i ∈ a ∧ ∃ j, succ j i) ∧ val T i f
  limit : ∀ i f, val Paths i f ↔ (i ∈ a ∧ lim i) ∧ DigitRow w L T z i f

theorem occurrencePlanFromSections {w a L C E Q z T Base Sym Paths Z S R : V}
    (tw : tower w a L C E Q) (types : ∀ i f, val T i f → RankedRoster w C i f)
    (zz : ∀ i, i ∈ Z ↔ i ∈ a ∧ void i) (ss : ∀ i, i ∈ S ↔ i ∈ a ∧ ∃ j, succ j i)
    (rr : ∀ i, i ∈ R ↔ i ∈ a ∧ lim i)
    (b : PlanSection false w L z Z T Base) (s : PlanSection false w L z S T Sym)
    (r : PlanSection true w L z R T Paths) : OccurrencePlan w a L C z T Base Sym Paths := by
  have ez : el Z = (fun i => i ∈ a ∧ void i) := funext fun i => propext (zz i)
  have es : el S = (fun i => i ∈ a ∧ ∃ j, succ j i) := funext fun i => propext (ss i)
  have er : el R = (fun i => i ∈ a ∧ lim i) := funext fun i => propext (rr i)
  refine ⟨⟨ez ▸ b.1,es ▸ s.1,er ▸ r.1,?_,?_,?_⟩,
    fun i f => (b.2 i f).trans (and_congr_left fun _ => zz i),
    fun i f => (s.2 i f).trans (and_congr_left fun _ => ss i),
    fun i f => (r.2 i f).trans (and_congr_left fun _ => rr i)⟩
  · intro i f ib
    obtain ⟨iz,tf⟩ := (b.2 i f).mp ib
    have ⟨ia,zi⟩ := (zz i).mp iz
    exact retype (types i f tf) fun _ _ v =>
      (zeroCode tw (.inl ia) zi).mp (typed (types i f tf) v).2
  · exact fun i f v => types i f ((s.2 i f).mp v).2
  · intro i f v
    have df : DigitRow w L T z i f := ((r.2 i f).mp v).2
    refine retype df.1 ?_
    intro k p kp
    obtain ⟨_,_,_,_,_,dp⟩ := (df.2 k p).mp kp
    exact dp.1

end IU4102.Native
