import IU1635Book
/-! Construct all θ stages by ordinal recursion. Only the set of
legal earlier conditions is passed to the next step. This is why
the signed tests never require an identification of abstract copies
of a Boolean algebra. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}
open ShelahActual
local notation "V" => Stage (succ ν)
local notation "T" => Stage θ
local notation "P" => Prep θ ν
local notation "B" => PosetRO P
local notation "Atom" => ExactAtom V
namespace Gates
variable {g : Gates θ ν}

local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
local notation "Raw" => (P × Data θ ν)

structure Stations (θ ν : Cardinal.{u}) where
  H : (Stage θ) → Name (PosetRO (Prep θ ν))
  M : ∀ i, (Stage (succ ν)) → ActualStation (H i)
  trans : ∀ i, NamedTransitive (H i)
  station : ∀ i, ∃ (I : Type u) (params : I → Name (PosetRO (Prep θ ν))), ∀ j : (Stage (succ ν)),
    ActualStationExtension (H i) params i j (fun k => M i k.val) (M i j)

theorem stations (h : Hyp (succ ν) θ ν) : Nonempty (Stations θ ν) := by
  classical
  let X := ULift.{u} (Fin 1)
  let m (_ : X) : Name B := check (ordPreset (succ ν).ord)
  have hm : #X ≤ ν := by
    simp only [X,mk_uLift,mk_fin,Cardinal.lift_natCast]
    exact Cardinal.natCast_le_aleph0.trans h.reg.aleph0_le
  let b := Classical.choice (stage_nonempty_of_regular (isRegular_succ h.reg.aleph0_le))
  choose H M ht _ _ hs using fun i : T =>
    actual_full_station_sequence_constructed_ambient h.reg (fun k hk _ => h.gch k hk) m hm i b
  exact ⟨⟨H,M,ht,fun i => ⟨X,m,hs i⟩⟩⟩

namespace Stations
variable (m : Stations θ ν) (f : Stage θ → Bank θ ν)

def matrix (K : Bank θ ν) (D : Set Raw) (x y : V) : PosetRO D := by
  classical
  exact if x = y then ⊤ else
    ⨆ p : {p : D // p.val ∈ (K (min x y) (max x y)).val}, condition p.val

def guest (K : Bank θ ν) (D : Set Raw) : Name (PosetRO D) :=
  graphMatrix L (matrix K D)

theorem read_guest (K : Bank θ ν) (D : Set Raw) (x y : V) :
    checkedGraphRead (succ ν).ord (succ ν).ord (guest K D) x y = matrix K D x y :=
  ground_graphMatrix_read _ (ordLabel_inj _) _ _ _

abbrev domain (g : Gates θ ν) (i : T) : Set Raw :=
  {x | (∀ z ∈ x.2.entries, z.1 ∈ Iio i) ∧ g.Legal x.1 x.2}

abbrev Rule (θ ν : Cardinal.{u}) :=
  ((ExactAtom (Stage (succ ν))) → LowerSet (Prep θ ν × Data θ ν)) × ((ExactAtom (Stage (succ ν))) → (ExactAtom (Stage (succ ν))) → LowerSet (Prep θ ν × Data θ ν))

def atIndex (g : Gates θ ν) (i : T) : Rule θ ν := (g.one i,g.two i)
def join (v : T → Rule θ ν) : Gates θ ν := ⟨fun i => (v i).1,fun i => (v i).2⟩

theorem domain_eq {g k : Gates θ ν} {i : T}
    (h : ∀ j < i, atIndex g j = atIndex k j) : domain g i = domain k i := by
  have go (g k : Gates θ ν) (h : ∀ j < i, atIndex g j = atIndex k j) :
      domain g i ⊆ domain k i := by
    rintro x ⟨hx,hl⟩
    refine ⟨hx,fun j a ha => ?_⟩
    have he := h j (hx _ ha)
    have h1 : g.one j = k.one j := congrArg Prod.fst he
    have h2 : g.two j = k.two j := congrArg Prod.snd he
    rw [← h1,← h2]
    exact hl j a ha
  exact Subset.antisymm (go g k h) (go k g (fun j hj => (h j hj).symm))

def lower (D : Set Raw) (a : PosetRO D) : LowerSet Raw :=
  ⟨{x | ∃ p : D, x ≤ p.val ∧ condition p ≤ a},
    fun _ _ he ⟨p,hp,ha⟩ => ⟨p,he.trans hp,ha⟩⟩

theorem lower_at (D : Set Raw) (a : PosetRO D) (p : D) :
    p.val ∈ lower D a ↔ condition p ≤ a :=
  ⟨fun ⟨q,hp,ha⟩ => (condition_mono (show p ≤ q from hp)).trans ha,fun h => ⟨p,le_rfl,h⟩⟩

def rule (i : T) (D : Set Raw) (C : PrefixHead T D ν) : Rule θ ν :=
  (fun a => lower D (stageOneTest C (m.M i) a),
    fun a b => lower D (stageTwoTest C (guest (f i) D) a b))

def standard (D : Set Raw) := ∃ C : PrefixHead T D ν, ∀ x : D, C.read x = (x.val.1,x.val.2.graph)

def next (i : T) (D : Set Raw) : Rule θ ν := by
  classical
  exact if he : standard D then m.rule f i D he.choose else (fun _ => ⊥,fun _ _ => ⊥)

theorem next_eq (i : T) (g : Gates θ ν) :
    m.next f i (domain g i) = m.rule f i (domain g i) (g.head (Iio i)) := by
  have hh : standard (domain g i) := ⟨g.head (Iio i),fun _ => rfl⟩
  rw [next,dite_eq_left hh]
  have unique (C D : PrefixHead T (domain g i) ν) (he : ∀ x, C.read x = D.read x) : C = D := by
    cases C
    cases D
    exact congrArg (fun x => x) (by cases funext he; rfl)
  rw [unique hh.choose (g.head (Iio i)) hh.choose_spec]

def earlier (i : T) (a : ∀ j : T, j < i → Rule θ ν) : Gates θ ν :=
  join (fun j => if h : j < i then a j h else (fun _ => ⊥,fun _ _ => ⊥))

def step (i : T) (a : ∀ j : T, j < i → Rule θ ν) : Rule θ ν :=
  m.next f i (domain (earlier i a) i)

def gates : Gates θ ν := join (wellFounded_lt.fix (m.step f))

theorem recurse (i : T) : atIndex (m.gates f) i =
    m.rule f i (domain (m.gates f) i) ((m.gates f).head (Iio i)) := by
  let v := wellFounded_lt.fix (m.step f)
  have he : domain (earlier i (fun j _ => v j)) i = domain (m.gates f) i := by
    apply domain_eq
    intro j hj
    change ((if h : j < i then v j else _).1,(if h : j < i then v j else _).2) = v j
    rw [dite_eq_left hj]
  calc
    atIndex (m.gates f) i = v i := rfl
    _ = m.step f i (fun j _ => v j) := WellFounded.fix_eq _ _ _
    _ = _ := by rw [step,he,m.next_eq]

def script : Script (m.gates f) where
  H := m.H
  M := m.M
  R i := guest (f i) (domain (m.gates f) i)
  trans := m.trans
  station := m.station
  sym i x y := by
    by_cases e : x = y
    · subst y
      rfl
    rw [read_guest,read_guest,matrix,matrix,ite_eq_right e,ite_eq_right (Ne.symm e),min_comm,max_comm]
  refl i x := by rw [read_guest,matrix,ite_eq_left rfl]
  tests i p := by
    let g := m.gates f
    have he := m.recurse f i
    constructor
    · intro a
      have h1 := congrArg (fun x => x.1 a) he
      change p.val ∈ (atIndex g i).1 a ↔ _
      rw [h1]
      exact lower_at _ _ p
    · intro a b
      have h2 := congrArg (fun x => x.2 a b) he
      change p.val ∈ (atIndex g i).2 a b ↔ _
      rw [h2]
      exact lower_at _ _ p

theorem follows : (m.script f).Follows f := by
  intro i x y hxy
  exact (read_guest (f i) (domain (m.gates f) i) x y).trans (by
    rw [matrix,ite_eq_right hxy.ne,min_eq_left hxy.le,max_eq_right hxy.le]
    rfl)

end Stations
end Gates
end IU1635
