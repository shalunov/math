import IU1635Recursion

/-! Carry a source-pair parameter family on the original selected
chains themselves. Its inputs at t are the actual proper prefix, the
earlier station heights and the guest name on that prefix. -/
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
namespace Stations
open EastonBV.SetFormula

structure Site (t : T) where
  H : Name B
  M : V → ActualStation H
  trans : NamedTransitive H
  station : ∃ (I : Type u) (params : I → Name B), ∀ j : V,
    ActualStationExtension H params t j (fun k => M k.val) (M j)

def family (a : ∀ t : T, Site (ν := ν) t) : Stations θ ν :=
  ⟨fun i => (a i).H,fun i => (a i).M,fun i => (a i).trans,fun i => (a i).station⟩

abbrev Parameter (θ ν : Cardinal.{u}) :=
  ∀ t : Stage θ, ∀ Z : Set (Prep θ ν × Data θ ν),
    (Iio t → Stage (succ ν) → Stage (succ ν) → PosetRO (Prep θ ν)) →
    Name (PosetRO Z) → Stage (succ ν) × Stage (succ ν) → Name (PosetRO (Prep θ ν))

variable (f : Stage θ → Bank θ ν) (mask : Parameter θ ν)

def carries (m : Stations θ ν) : Prop :=
  ∀ i, (∀ e, mem (check (ordPreset (succ ν).ord)) (m.M i e).hull = ⊤) ∧
    ∀ e x y, ordinalTrace L (m.M i e).hull x ⊓ ordinalTrace L (m.M i e).hull y ≤
      mem (mask i (domain (m.gates f) i) (fun j => printedHeightTest (m.M j.val))
        ((m.script f).R i) (x,y)) (m.M i e).hull

theorem agrees {a b : ∀ t : T, Site (ν := ν) t} (i : T) (ha : ∀ j < i, a j = b j) :
    domain ((family a).gates f) i = domain ((family b).gates f) i := by
  induction i using (wellFounded_lt (α := T)).induction with
  | h i ih =>
    apply domain_eq
    intro j hj
    rw [recurse,recurse,← next_eq,← next_eq,ih j hj (fun k hk => ha k (hk.trans hj))]
    unfold next
    split
    · dsimp only [rule,family]
      rw [ha j hj]
    · rfl

theorem select (h : Hyp (succ ν) θ ν) :
    ∃ m : Stations θ ν, m.carries f mask := by
  classical
  let b := Classical.choice (stage_nonempty_of_regular (isRegular_succ h.reg.aleph0_le))
  let m₀ := Classical.choice (stations h)
  let ext (t : T) (a : ∀ j, j < t → Site (ν := ν) j) (j : T) : Site (ν := ν) j :=
    if hj : j < t then a j hj else ⟨m₀.H j,m₀.M j,m₀.trans j,m₀.station j⟩
  let F (t : T) (a : ∀ j, j < t → Site (ν := ν) j) :=
    let m := family (ext t a)
    mask t (domain (m.gates f) t) (fun j => printedHeightTest (a j.val j.property).M)
      (guest (f t) (domain (m.gates f) t))
  have pick (t : T) (a : ∀ j, j < t → Site (ν := ν) j) :
      ∃ w : Site (ν := ν) t, (∀ e, mem (check (ordPreset (succ ν).ord)) (w.M e).hull = ⊤) ∧
        ∀ e x y, ordinalTrace L (w.M e).hull x ⊓ ordinalTrace L (w.M e).hull y ≤
          mem (F t a (x,y)) (w.M e).hull := by
    obtain ⟨H,M,ht,hj,hm,hs⟩ := actual_full_stations_with_source_pair_family
      h.reg (fun k hk _ => h.gch k hk) (F t a) t b
    exact ⟨⟨H,M,ht,hs⟩,hj,hm⟩
  let a : ∀ i, Site (ν := ν) i := wellFounded_lt.fix (fun i prev => (pick i prev).choose)
  refine ⟨family a,fun t => ?_⟩
  let prev (j : T) (_ : j < t) := a j
  have he : a t = (pick t prev).choose := WellFounded.fix_eq _ _ _
  have hd := agrees f (a := ext t prev) (b := a) t (fun j hj => by
    dsimp only [ext]
    rw [dite_eq_left hj])
  have hf : F t prev = mask t (domain ((family a).gates f) t)
      (fun j => printedHeightTest ((family a).M j.val)) (((family a).script f).R t) := by
    dsimp only [F]
    rw [hd]
    rfl
  have hp := (pick t prev).choose_spec
  rw [← he,hf] at hp
  exact hp

end Stations
end Gates
end IU1635
