import IU4102PathParents
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def RungAgreement (L E i f g n : V) : Prop :=
  ∀ r x y, rel L i n r → val f n x → val g n y → rel E r x y

def rungAgreementF (L E i f g n : Nat) : F :=
  .all <| .all <| .all <| .imp (relF (L+3) (i+3) (n+3) 2) <|
    .imp (valF (f+3) (n+3) 1) <| .imp (valF (g+3) (n+3) 0) (relF (E+3) 2 1 0)

theorem rungAgreementS (s : Nat → V) (L E i f g n : Nat) :
    sat (rungAgreementF L E i f g n) s ↔
      RungAgreement (s L) (s E) (s i) (s f) (s g) (s n) := by
  simp only [rungAgreementF,RungAgreement,sat,relS,valS,push]

/-- The physical induction is internal on the actual omega. If
the current successor node compares by its ordinary row test and
the preceding path node, the whole limit kernel compares precisely
all ordinary row tests. The rung-local data are checked separately. -/
theorem limitRungInduction (H : ZF V) {w a L C E Q i f g : V} {M : V → Prop}
    (hw : omega w) (tw : tower w a L C E Q) (ia : le i a) (li : lim i)
    (dom : ∀ n, LadderDomain L i n ↔ n ∈ w) (cf : row C i f) (cg : row C i g)
    (local' : ∀ n, n ∈ w →
      (RungAgreement L E i f g n ↔ M n ∧ ∀ m, succ m n → RungAgreement L E i f g m)) :
    rel E i f g ↔ ∀ n, n ∈ w → M n := by
  refine (limitValueKernel H tw ia li cf cg).trans ⟨?_,?_⟩
  · intro all n nw
    exact ((local' n nw).mp (all n)).1
  · intro m
    have all := stepInduction H hw (RungAgreement L E i f g) (rungAgreementF 1 2 3 4 5 0)
      (push L (push E (push i (push f fun _ => g))))
      (by intros; simp only [rungAgreementS,push])
      (fun n nw vz => (local' n nw).mpr ⟨m n nw,fun k s => (vz k (succMem s)).elim⟩)
      (fun k n _ nw kn ih => (local' n nw).mpr ⟨m n nw,fun j jn => (succUniq H jn kn).symm ▸ ih⟩)
    exact fun n r x y nr => all n ((dom n).mp ⟨r,nr⟩) r x y nr

/-- Base-stage parent test of a literal address tree. At the first
rung both actual nodes have no parent, so equality is exactly the
literal mask comparison, with no unused parent witness. -/
theorem rootRungMaskKernel (H : ZF V)
    {w a L W C E Q i p q n r j k l P R S M A G K d D T prev prev' U V' x y : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (space : SpacedLadders w a L) (ia : i ∈ a) (ra : le r a) (z : void n) (sj : succ j r)
    (pk : PhysicalLocation w L W i p n r k) (ql : PhysicalLocation w L W i q n r l)
    (phys : ∀ k s m, ParentCoord P k s m ↔ PhysicalParent w a L W r k s m)
    (gA : fam A (fun r => le r a)) (tA : ∀ r x, val A r x → row C r x)
    (eM : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z)
    (plan : ParentPlan w j P) (hR : fam R (el r)) (hS : fam S (el r))
    (rg : ∀ r f, val R r f → RankedRoster w C r f) (sg : ∀ r f, val S r f → RankedRoster w C r f)
    (tag : BinaryRankTags C E j G K) (gd : graph D (el w) (fun S => sub S w))
    (gt : graph T (el w) (fun S => sub S w)) (pr : RankedRoster w C j prev)
    (ps : RankedRoster w C j prev') (ku : val D k U) (lv : val T l V')
    (xx : AddressSlotOutput w C j M P R D prev G K d k x)
    (yy : AddressSlotOutput w C j M P S T prev' G K d l y) :
    rel E r x y ↔ SelectedMatch E j U V' prev prev' ∧ SelectedMatch E j V' U prev' prev := by
  have no : ¬ ∃ s m, ParentCoord P k s m := by
    rintro ⟨s,m,v⟩
    exact physicalRootHasNoParent space ia z pk ⟨s,m,(phys k s m).mp v⟩
  have no' : ¬ ∃ s m, ParentCoord P l s m := by
    rintro ⟨s,m,v⟩
    exact physicalRootHasNoParent space ia z ql ⟨s,m,(phys l s m).mp v⟩
  exact (actualSuccessorSlotKernel H hw ha lad tw ra sj gA tA eM plan hR hS rg sg
    (fun r s n m p _ => (no ⟨r,n,p⟩).elim) tag gd gt pr ps ku lv xx yy).trans
      ⟨fun ⟨a,b,_⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨a,b,.inl ⟨no,no'⟩⟩⟩

/-- At a positive address depth the two selected masks compare
exactly, and the additional field is precisely equality at the
previous depth of these same physical paths. -/
theorem successorRungMaskKernel (H : ZF V)
    {w a L W C E Q i p q n m r s j k l k₀ l₀ P R S M A G K d D T prev prev' U V' x y g h b c : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (space : SpacedLadders w a L) (ia : i ∈ a) (ra : le r a) (sj : succ j r)
    (nw : n ∈ w) (mw : m ∈ w) (mn : succ m n)
    (pk : PhysicalLocation w L W i p n r k) (ql : PhysicalLocation w L W i q n r l)
    (pk₀ : PhysicalLocation w L W i p m s k₀) (ql₀ : PhysicalLocation w L W i q m s l₀)
    (phys : ∀ k s m, ParentCoord P k s m ↔ PhysicalParent w a L W r k s m)
    (gA : fam A (fun r => le r a)) (tA : ∀ r x, val A r x → row C r x)
    (eM : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z)
    (plan : ParentPlan w j P) (hR : fam R (el r)) (hS : fam S (el r))
    (rg : ∀ r f, val R r f → RankedRoster w C r f) (sg : ∀ r f, val S r f → RankedRoster w C r f)
    (tag : BinaryRankTags C E j G K) (gd : graph D (el w) (fun S => sub S w))
    (gt : graph T (el w) (fun S => sub S w)) (pr : RankedRoster w C j prev)
    (ps : RankedRoster w C j prev') (ku : val D k U) (lv : val T l V')
    (xx : AddressSlotOutput w C j M P R D prev G K d k x)
    (yy : AddressSlotOutput w C j M P S T prev' G K d l y)
    (rs : val R s g) (ss : val S s h) (kb : val g k₀ b) (lc : val h l₀ c) :
    rel E r x y ↔
      SelectedMatch E j U V' prev prev' ∧ SelectedMatch E j V' U prev' prev ∧ rel E s b c := by
  have one (r' s' n' m' : V) (pk' : ParentCoord P k r' n') (ql' : ParentCoord P l s' m') : r' = s' :=
    physicalParentRank H lad space ((phys k r' n').mp pk') ((phys l s' m').mp ql')
  exact (actualSuccessorSlotKernel H hw ha lad tw ra sj gA tA eM plan hR hS rg sg one
    tag gd gt pr ps ku lv xx yy).trans (and_congr_right fun _ =>
      and_congr_right fun _ => actualPathParentKernel H ia nw mw mn pk ql pk₀ ql₀ phys plan
          hR hS rg sg rs ss kb lc)

end IU4102.Native
