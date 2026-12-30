import FirstJump.Internal.Estimates.Layout

/-! One prefix, two normalized finite arrays at every n,q,d. Both use
the literal Coding vertex and the canonical scalar decoder. -/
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
open FirstJump.Scalar.Internal RR.Internal.Reading

def Scheme (M : Model.{u}) := N M → Selector M → N M → Layout M

def front (R : Real M) (L : N M) (y : Real M) := Cyl y L = Cyl R L

def prices (S : Scheme M) (H : N M → Real M → N M → Fn M) (P : Real M → Prop)
    (L : N M) (X : Real M) : Family M :=
  fun n x q d => (S n q d).price H P q L d n x X

variable {S₀ : Scheme M} {L ℓ n d : N M} {q : Selector M} {X R : Real M}

theorem front_fixed (h : Majorant H) (l : L ≤ d) (r t : Real M) (i : N M) :
    front R L (join r (extTape t (pos (Coding.Internal.plan H) d)
      (width (Coding.Internal.plan H) d) i)) ↔ front R L (join r t) := by
  unfold front
  rw [cyl_eq (prefix_fixed (clock h.internal) r t l i)]

theorem prefix_cost (R : Real M) (L : N M) : vol (front R L) L = Dyad.unit L := by
  unfold vol front
  rw [cylinder_size]
  rfl

def PairApprox (H : N M → Real M → N M → Fn M) (P : Real M → Prop)
    (L d n : N M) (x X : Real M) (q : Selector M) (a b : Dyad M) :=
  ∀ k, ∃ t : Layout M, k ≤ (t.frame X).level ∧ t.Good q ∧ (t.frame X).Fits H d ∧
    Thin (fun r => ¬(t.frame X).D r) k ∧
    Close a ((t.frame X).score P q L (width (Coding.Internal.plan H) d)
      (positive H d n (t.frame X).level x)) (Dyad.unit (S d)) ∧
    Close b ((t.frame X).score P q L (width (Coding.Internal.plan H) d)
      (negative H d n (t.frame X).level x)) (Dyad.unit (S d))

theorem PairApprox.grid {P : Real M → Prop} {x : Real M} {a b : Dyad M}
    (p : PairApprox H P L d n x X q a b) :
    StepGrid H (action X) P q L d n x a b := by
  intro k
  obtain ⟨t,l,g,v,_,e⟩ := p k
  exact ⟨t.frame X,l,Layout.legal g X,v,e⟩

/-- Input for dyadic truncations of a martingale majorant. The same
layout works on the whole strip. It has no dependence on x or X.
Compatibility compares on a common refinement, before taking limits. -/
structure Compatible (H : N M → Real M → N M → Fn M) (R : Real M)
    (L ℓ : N M) (S₀ : Scheme M) : Prop where
  good : ∀ n, 1 ≤ n → ∀ q d, (S₀ n q d).Good q
  fits : ∀ n, 1 ≤ n → ∀ q d X, ((S₀ n q d).frame X).Fits H d
  valid : ∀ n, 1 ≤ n → ∀ x q X, Strip ℓ X →
    InternalSeq (prices S₀ H (front R L) L X n x q) ∧
    InternalSeq (prices S₀ H universeSet L X n x q)
  refine : ∀ P, P = front R L ∨ P = universeSet → ∀ n, 1 ≤ n → ∀ x q d X,
    Strip ℓ X → (P = universeSet ∨ L ≤ d) →
    PairApprox H P L d n x X q (prices S₀ H P L X n x q (S d)) (prices S₀ H P L X n x q d)
  start : ∀ n, 1 ≤ n → ∀ x q d X, Strip ℓ X → ∀ k, ∃ t : Layout M,
    k ≤ (t.frame X).level ∧ t.Good q ∧ (t.frame X).Fits H d ∧ Thin (fun r => ¬(t.frame X).D r) k ∧
    Close (prices S₀ H universeSet L X n x q d) (t.price H universeSet q L d n x X) (Dyad.unit n)

theorem Compatible.grids (h : Compatible H R L ℓ S₀) (u : Strip ℓ X) :
    Grids H (action X) (front R L) L L (prices S₀ H (front R L) L X)
      (prices S₀ H universeSet L X) where
  valid := fun n a x q => h.valid n a x q X u
  step := fun n a x q d l => (h.refine _ (.inl rfl) n a x q d X u (.inr l)).grid
  common := fun n a _ q d =>
    ⟨(S₀ n q d).frame X,Layout.legal (h.good n a q d) X,h.fits n a q d X,rfl,rfl⟩
  free := fun n a x q d => (h.refine _ (.inr rfl) n a x q d X u (.inl rfl)).grid
  initial := by
    intro n a x q d k
    obtain ⟨t,l,g,v,_,e⟩ := h.start n a x q d X u k
    exact ⟨t.frame X,l,Layout.legal g X,v,e⟩

end FirstJump.Internal.Estimates
