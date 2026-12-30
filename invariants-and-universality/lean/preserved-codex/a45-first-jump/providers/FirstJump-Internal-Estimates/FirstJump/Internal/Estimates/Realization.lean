import FirstJump.Internal.Estimates.CodingRows

/-! A common grid for restricted and unrestricted means allows the
prefix to be discarded before the joint-density comparison. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal.Rounding
open FirstJump.Coding.Internal
variable {H : N M → Real M → N M → Fn M}
open RR.Internal.Reading
variable {T : Real M → Real M} {q : Selector M} {P : Real M → Prop}
    {r d n L k : N M} {x : Real M} {a b : Dyad M}

theorem Frame.Legal.drop {t : Frame M} (h : t.Legal T q)
    (p : Region M P) {φ : Kernel M} (u : KernelD φ) (L i j : N M) :
    t.history P L φ i j ≤ t.history universeSet L φ i j := by
  unfold Frame.history
  by_cases v : t.D (point t.cr i)
  · rw [ite_eq_left v,ite_eq_left v]
    apply stretch_mono
    apply sigma_mono (h.entry_in p u i j) (h.entry_in (univR M) u i j)
    intro s _
    unfold Frame.entry universeSet
    dsimp only
    rw [ite_eq_left trivial]
    split
    · exact refl _
    exact zle _
  rw [ite_eq_right v]
  exact zle _

def DropGrid (H : N M → Real M → N M → Fn M) (T : Real M → Real M)
    (P : Real M → Prop) (q : Selector M) (L d n : N M) (x : Real M) (a b : Dyad M) :=
  ∃ t : Frame M, t.Legal T q ∧ t.Fits H d ∧
    a = t.score P q L 0 (first H d n t.level x) ∧
    b = t.score universeSet q L 0 (first H d n t.level x)

theorem DropGrid.restrict (h : GridDef H) (p : Region M P)
    (u : DropGrid H T P q L d n x a b) : Restrict q a b := by
  obtain ⟨t,g,_,rfl,rfl⟩ := u
  let φ := first H d n t.level x
  have v : KernelD φ := firstD h _ _ _ _
  intro i
  exact ⟨t.toTable L 0 (fun _ => 0),t.history P L φ,t.history universeSet L φ,
    g.histD p v _,g.histD (univR M) v _,fun _ _ _ _ => g.drop p v _ _ _,
    ⟨Dyad.add_right _ _,Dyad.add_right _ _⟩,⟨Dyad.add_right _ _,Dyad.add_right _ _⟩⟩

/-- All approximation predicates refer to finite sums of the provider's
actual H columns. The two costs and both signed-step inequalities are
derived. r is the depth where the prefix is settled. -/
structure Grids (H : N M → Real M → N M → Fn M) (T : Real M → Real M)
    (P : Real M → Prop) (r L : N M) (F U : Family M) : Prop where
  valid : ∀ n, 1 ≤ n → ∀ x q, InternalSeq (F n x q) ∧ InternalSeq (U n x q)
  step : ∀ n, 1 ≤ n → ∀ x q d, r ≤ d →
    StepGrid H T P q L d n x (F n x q (S d)) (F n x q d)
  common : ∀ n, 1 ≤ n → ∀ x q d, DropGrid H T P q L d n x (F n x q d) (U n x q d)
  free : ∀ n, 1 ≤ n → ∀ x q d,
    StepGrid H T universeSet q L d n x (U n x q (S d)) (U n x q d)
  initial : ∀ n, 1 ≤ n → ∀ x q d,
    StartGrid H T universeSet q L d n x (U n x q d)

def startCost (H : N M → Real M → N M → Fn M) (L : N M) (d : N M) := stretch (states H d) L

theorem Grids.finite {F U : Family M} (g : Grids H T P r L F U)
    (h : Majorant H) (p : Region M P) :
    FiniteData T r (pow L) (startCost H L) F U where
  valid := g.valid
  step := fun n y x q d l => (g.step n y x q d l).change h p
  discard := fun n y x q d => (g.common n y x q d).restrict h.internal p
  free := fun n y x q d => (g.free n y x q d).change h (univR M)
  initial := fun n y x q d => (g.initial n y x q d).initial h (univR M)

end FirstJump.Internal.Estimates
