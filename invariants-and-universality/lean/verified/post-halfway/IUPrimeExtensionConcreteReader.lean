import IUPrimeExtensionCompactWalk

open Set Function MeasureTheory
open scoped Classical
namespace InvariantsUniversality.PrimeExtension
namespace ClosedEdgePresentation

variable {E : Cantor → Cantor → Prop} (P : ClosedEdgePresentation E)

def readWalk (x : Cantor) (p : PrimeAddress) : Prop :=
  exactWalk (P.shortEdge p.1 p.2.2) (p.2.2 0) p.2.1 (wordRead p.1 x)

noncomputable def concreteRead (x : Cantor) : Bits PrimeAddress :=
  fun p => decide (P.readWalk x p)

theorem concreteRead_continuous : Continuous P.concreteRead := by
  apply continuous_pi
  rintro ⟨n,u,b⟩
  exact (continuous_of_discreteTopology :
    Continuous (fun v : PrimeWord n => (decide (exactWalk (P.shortEdge n b) (b 0) u v) : Bool))).comp
      (continuous_wordRead n)

theorem readWalk_mono {x : Cantor} {n : ℕ} {w : PrimeWord n} {a b : PrimeBudget n}
    (h : P.readWalk x ⟨n,w,a⟩) (le : ∀ i,a i ≤ b i) : P.readWalk x ⟨n,w,b⟩ :=
  exactWalk_more (exactWalk_mono h (fun _ _ h => P.shortEdge_mono h le))
    (le 0) (P.shortEdge_refl _ _)

theorem readWalk_mono_delay (x : Cantor) (p : PrimeAddress)
    (s t : PrimeDelay) (h : ∀ i,s i ≤ t i)
    (hz : P.concreteRead x (delayAddress p s) = true) :
    P.concreteRead x (delayAddress p t) = true := by
  rcases p with ⟨n,w,b⟩
  exact decide_eq_true_eq.mpr (P.readWalk_mono (decide_eq_true_eq.mp hz)
    (fun i => Nat.add_le_add_left (h i) _))

def prependEdge (s : PrimeDelay) : PrimeDelay := fun i => if i=0 then 1 else s (i-1)

theorem readWalk_forward (x y : Cantor) (h : E x y) :
    ∃ s : PrimeDelay,∀ p,(P.concreteRead x p = true ∨ P.concreteRead y p = true) →
      P.concreteRead x (delayAddress p s) = true ∧ P.concreteRead y (delayAddress p s) = true := by
  obtain ⟨r,hr⟩ := (P.represents x y).mp h
  let s := prependEdge r
  refine ⟨s,?_⟩
  rintro ⟨n,u,b⟩ hp
  let b' : PrimeBudget n := fun i=>b i+s i
  have len : b' 0 = b 0 + 1 := by simp [b',s,prependEdge]
  have les (i : Fin (n+1)) : b i ≤ b' i := Nat.le_add_right _ _
  have side : P.shortEdge n b' (wordRead n x) (wordRead n y) := by
    refine ⟨tapeMake x y r,hr,rfl,rfl,?_⟩
    intro i
    change r i.val ≤ b i.succ + (if i.succ.val=0 then 1 else r (i.succ.val-1))
    simp only [Fin.val_succ,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    omega
  have side' := P.shortEdge_symm side
  have walk (v w : Cantor)
      (hv : P.readWalk v ⟨n,u,b⟩) (e : P.shortEdge n b' (wordRead n v) (wordRead n w)) :
      P.readWalk w ⟨n,u,b'⟩ := by
    have first : exactWalk (P.shortEdge n b') (b 0) u (wordRead n v) :=
      exactWalk_mono hv (fun _ _ e=>P.shortEdge_mono e les)
    have h := exactWalk_append first (exactWalk_single e)
    change exactWalk (P.shortEdge n b') (b' 0) u (wordRead n w)
    rwa [len]
  change (decide (P.readWalk x ⟨n,u,b'⟩) = true ∧
    decide (P.readWalk y ⟨n,u,b'⟩) = true)
  rw [decide_eq_true_eq,decide_eq_true_eq]
  change (decide (P.readWalk x ⟨n,u,b⟩) = true ∨
    decide (P.readWalk y ⟨n,u,b⟩) = true) at hp
  rw [decide_eq_true_eq,decide_eq_true_eq] at hp
  exact hp.elim (fun h => ⟨P.readWalk_mono h les,walk x y h side⟩)
    (fun h => ⟨walk y x h side',P.readWalk_mono h les⟩)

theorem readWalk_backward (hrefl : ∀ x,E x x) (htrans : ∀ x y z,E x y → E y z → E x z)
    (x y : Cantor) (h : ∃ s : PrimeDelay,∀ p,
      (P.concreteRead x p = true ∨ P.concreteRead y p = true) →
      P.concreteRead x (delayAddress p s) = true ∧ P.concreteRead y (delayAddress p s) = true) :
    E x y := by
  obtain ⟨s,hs⟩ := h
  apply P.all_bounded_walks_give_relation hrefl htrans (s:=s)
  intro n
  let p : PrimeAddress := ⟨n,wordRead n x,fun _=>0⟩
  have h0 : P.readWalk x p := exactWalk_zero _
  have active : P.concreteRead x p = true := decide_eq_true_eq.mpr h0
  have h' : P.readWalk y (delayAddress p s) := decide_eq_true_eq.mp (hs p (Or.inl active)).2
  have eq : delayAddress p s = ⟨n,wordRead n x,budgetLevel s n⟩ := by
    change (⟨n,wordRead n x,fun i => 0+s i⟩ : PrimeAddress) = ⟨n,wordRead n x,fun i=>s i⟩
    simp only [Nat.zero_add]
  rw [eq] at h'
  exact h'

noncomputable def toCompensatedReader (hrefl : ∀ x,E x x)
    (htrans : ∀ x y z,E x y → E y z → E x z) : CompensatedReader E where
  read := P.concreteRead
  cont := P.concreteRead_continuous
  mono := P.readWalk_mono_delay
  forward := P.readWalk_forward
  backward := P.readWalk_backward hrefl htrans

end ClosedEdgePresentation

theorem cantor_borel_equivalence_reduces_to_borel_ideal {E : Cantor → Cantor → Prop}
    (hE : MeasurableSet {p : Cantor × Cantor | E p.1 p.2})
    (hrefl : ∀ x,E x x) (hsymm : ∀ x y,E x y → E y x)
    (htrans : ∀ x y z,E x y → E y z → E x z) :
    ∃ (J : BitIdeal PrimeAddress) (f : Cantor → Bits PrimeAddress), J.Borel ∧ Continuous f ∧
      ∀ x y,J.Rel (f x) (f y) ↔ E x y := by
  obtain ⟨P⟩ := closedEdgePresentation_of_borel hE hrefl hsymm
  let R := P.toCompensatedReader hrefl htrans
  obtain ⟨J,mJ,hR⟩ := R.ideal_reduction hE
  exact ⟨J,R.read,mJ,R.cont,hR⟩

end InvariantsUniversality.PrimeExtension
