import IUEndExactControlledHaar

open Set Function Ordinal Order MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
noncomputable section
universe u v f o

/-- Finite threshold counts compare against the actual nonerased
mass, not necessarily the total mass of the ambient law. -/
theorem endUniversal_finite_cap_of_disjoint_front
    {X : Type f} {Ω : Type o} [MeasurableSpace Ω] (K : Setoid X)
    (A : X→Set Ω) (mA : ∀ x,MeasurableSet (A x))
    (dA : ∀ x y,¬K.r x y→Disjoint (A x) (A y))
    (μ : Measure Ω) (front : Set Ω) (total threshold : ℝ≥0∞)
    (inside : ∀ x,A x⊆front) (bound : μ front≤total) (hit : ∀ x,threshold≤μ (A x))
    (m : ℕ) (over : total < (↑(m+1) : ℝ≥0∞)*threshold) :
    ¬ Nonempty (Fin (m+1) ↪ Quotient K) := by
  rintro ⟨e⟩
  let B (i : Fin (m+1)) := A (Quotient.out (e i))
  have dis (i j : Fin (m+1)) (h : i≠j) : Disjoint (B i) (B j) := by
    apply dA _ _
    intro eq
    exact h (e.injective ((Quotient.out_eq (e i)).symm.trans ((Quotient.sound eq).trans (Quotient.out_eq (e j)))))
  have upper : (∑ i,μ (B i))≤total := by
    have he : μ (⋃ i : Fin (m+1),B i) = ∑' i : Fin (m+1), μ (B i) :=
      measure_iUnion dis (fun i=>mA (Quotient.out (e i)))
    rw [tsum_fintype] at he
    rw [← he]
    exact (measure_mono (iUnion_subset fun i=>inside (Quotient.out (e i)))).trans bound
  have lower : (↑(m+1) : ℝ≥0∞)*threshold≤∑ i,μ (B i) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,_root_.nsmul_eq_mul] using
      (Finset.sum_le_sum (fun i _=>hit (Quotient.out (e i))) :
        ∑ i : Fin (m+1),threshold ≤ ∑ i : Fin (m+1),μ (B i))
  exact over.not_ge (lower.trans upper)

/-- Cofinal boundedly visible cuts bound the exact number of terminal
classes. One of those fixed cuts distinguishes any given finite bank
of pairwise inequivalent original parameters, independently of the
sizes of all other cuts. -/
theorem endUniversal_terminal_cap_of_cofinal_finite_caps
    {a : Ordinal.{u}} (ha : 0<a) {X : Type f} {J : Type v}
    (L : LadderSystem.{u}) (f : X→(FS L a).carrier) (j : J→Ordinal.{u})
    (hj : ∀ i,j i≤a) (V : Set J) (cofinal : Chapter1.cut j V=a)
    (m : ℕ)
    (caps : ∀ i∈V,¬Nonempty (Fin (m+1) ↪ Quotient
        (⟨fun x y=>BankPrefix L a (j i) (f x) (f y),(bankPrefixEquiv L a (j i)).comap f⟩ : Setoid X))) :
    ¬Nonempty (Fin (m+1) ↪ Quotient
        (⟨fun x y=>(FS L a).rel (f x) (f y),(FS L a).equiv.comap f⟩ : Setoid X)) := by
  classical
  let K : Setoid X := ⟨fun x y=>(FS L a).rel (f x) (f y),(FS L a).equiv.comap f⟩
  rintro ⟨e⟩
  let p (i : Fin (m+1)) : X := Quotient.out (e i)
  have nd (i j : Fin (m+1)) (h : i≠j) : ¬(FS L a).rel (f (p i)) (f (p j)) := by
    intro rel
    have eq : Quotient.mk K (p i)=Quotient.mk K (p j) := Quotient.sound rel
    exact h (e.injective ((Quotient.out_eq (e i)).symm.trans (eq.trans (Quotient.out_eq (e j)))))
  have diff (i j : Fin (m+1)) (h : i≠j) :
      ∃ r : Rank a,¬ BankRosterEq L a r.1 (f (p i)) (f (p j)) := by
    by_contra hf
    apply nd i j h
    apply (bankPrefix_top ha _ _).1
    intro r _
    exact not_not.mp (fun nn=>hf ⟨r,nn⟩)
  let r (i j : Fin (m+1)) : Rank a := if h : i≠j then (diff i j h).choose else ⟨0,ha⟩
  let b := Finset.univ.sup (fun z : Fin (m+1)×Fin (m+1)=> (r z.1 z.2).1)
  have ba : b<a := Finset.sup_lt_iff ha |>.2 (fun z _=>(r z.1 z.2).2)
  have has : ∃ i∈V,b<j i := by
    by_contra hn
    have le : ∀ i∈V,j i≤b := fun i hi=>le_of_not_gt (fun h=>hn ⟨i,hi,h⟩)
    exact ba.not_ge (cofinal ▸ (Chapter1.cut_le_iff hj V).2 le)
  obtain ⟨i,hi,hbi⟩ := has
  let T : Setoid X := ⟨fun x y=>BankPrefix L a (j i) (f x) (f y),(bankPrefixEquiv L a (j i)).comap f⟩
  apply caps i hi
  refine ⟨⟨fun z=>Quotient.mk T (p z),?_⟩⟩
  intro x y eq
  by_contra hxy
  have h₁ : (r x y).1≤b := Finset.le_sup (f:=fun z : Fin (m+1)×Fin (m+1)=>(r z.1 z.2).1)
    (Finset.mem_univ (x,y))
  have hh := (Quotient.exact eq : T.r (p x) (p y)) (r x y) (h₁.trans_lt hbi)
  exact (show ¬BankRosterEq L a (r x y).1 (f (p x)) (f (p y)) by
    dsimp only [r]; rw [dite_eq_left hxy]; exact (diff x y hxy).choose_spec) hh

#print axioms endUniversal_finite_cap_of_disjoint_front
#print axioms endUniversal_terminal_cap_of_cofinal_finite_caps
end
end InvariantsUniversality.Chapter18
