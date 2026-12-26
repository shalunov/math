import IU931Birth
import IU931Prune

/-! Simultaneous stabilization of the finite approximations by a single
countable intersection of admissible deletions. -/
namespace InvariantsUniversality.ProductsAndOrbit931.Indexed
open Set Function HKLTerminal HKLFusion HKLColoring MeasureTheory

universe u
variable {X : Type u} {d : Code X} {B C : ℕ → ℕ → Set X} {n : ℕ}
    {p : Global n} {f : ℕ → ℕ}

theorem hit_after_cut (sub : C ≤ B) (h : live d (key d p f) C) :
    ∃ x ∈ heads d p f B, x ∈ region d n f C := by
  obtain ⟨l,hl⟩ := realize h
  have ha : Admissible p ⊤ (region d n f B) l := by
    refine ⟨hl.vertexPrefix,hl.wirePrefix,hl.oneClass,?_⟩
    intro v
    obtain ⟨all,old⟩ := hl.live v
    refine ⟨fun i => ?_,fun m hm => sub _ _ (old m hm)⟩
    obtain ⟨j,hj⟩ := all i
    exact ⟨j,sub i j hj⟩
  exact ⟨_,⟨l,ha,rfl⟩,hl.live _⟩

theorem region_measurable [MeasurableSpace X] (mB : ∀ i j, MeasurableSet (B i j)) :
    MeasurableSet (region d n f B) := by
  rw [show region d n f B = (⋂ i, ⋃ j, B i j) ∩ (⋂ m ∈ Iio n, B (d.k m) (f (d.k m)))
    from Set.ext fun _ => by simp [region]]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iUnion (mB i)).inter
    (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => mB _ _)

theorem growing [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (d : Code X) (cv : Continuous d.vertex) (ce : ∀ i j, Continuous (d.edge i j))
    (inc : ∀ i, Monotone (fun j => range (d.edge i j)))
    (nc : ¬ IndexColor (fun i j => range (d.edge i j))) :
    ∃ B : ℕ → ℕ → Set X, (∃ x, ∀ i, ∃ j, x ∈ B i j) ∧
      ∀ (n : ℕ) (p : Global n) (f : ℕ → ℕ), live d (key d p f) B → linked d p f B := by
  classical
  obtain ⟨B,mB,mb,pt,del,delAll⟩ :=
    index_prune _ (fun i j => analyticSet_range_of_polishSpace (ce i j)) inc nc
      (live d) (live_mono d)
  refine ⟨B,pt,?_⟩
  intro n p f h
  by_contra hn
  have mtop : MeasurableSet (graphOf (⊤ : Setoid X)) := by
    rw [show graphOf (⊤ : Setoid X) = univ from Set.ext fun _ => iff_of_true trivial trivial]
    exact MeasurableSet.univ
  have ana : AnalyticSet (heads d p f B) :=
    analytic_headSet (diag d f) cv (fun _ => ce _ _) p mtop (region_measurable mB) false
  by_cases seen : ∃ m < n, d.k m = d.k n
  · obtain ⟨m,hm,e⟩ := seen
    have keep := del _ h _ _ ana _ (old_edge hn hm e)
    obtain ⟨x,hx,hr⟩ := hit_after_cut (B := B) (by
      intro i j
      dsimp only
      split
      · exact sdiff_subset
      · exact Subset.rfl) keep
    have bad := hr.2 m hm
    simp only [e, le_refl, and_self, ite_true] at bad
    exact bad.2 hx
  · have fresh : ∀ m < n, d.k m ≠ d.k n := fun m hm eq => seen ⟨m,hm,eq⟩
    have keep := delAll _ h _ _ ana (new_edge hn mb fresh inc)
    obtain ⟨x,hx,hr⟩ := hit_after_cut (B := B) (by
      intro i j
      dsimp only
      split
      · exact sdiff_subset
      · exact Subset.rfl) keep
    obtain ⟨j,hj⟩ := hr.1 (d.k n)
    simp only [ite_true] at hj
    exact hj.2 hx

end InvariantsUniversality.ProductsAndOrbit931.Indexed
