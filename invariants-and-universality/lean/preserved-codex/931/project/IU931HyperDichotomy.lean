import IU931HyperPath
import IU931HyperStabilize
import IU931HyperAnalytic

/-! The analytic dihypergraph dichotomy for all arities at least two.
A Baire-space coding descends to the product of the selected finite sets. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set MeasureTheory HKLTerminal
universe u
variable {X : Type u}

def wrap (r i : ℕ) : Fin (r+2) := ⟨i % (r+2), Nat.mod_lt _ (by omega)⟩

private theorem decode_edges [TopologicalSpace X] (x : X) (r : ℕ)
    {H : Set (Fin (r+2) → X)} (ha : AnalyticSet H) :
    ∃ E : Baire → ℕ → X, Continuous E ∧
      (∀ t i, E t (i % (r+2)) = E t i) ∧
      (∀ h ∈ H, ∃ t, ∀ i, E t i = h (wrap r i)) ∧
      (H.Nonempty → ∀ t, (fun i : Fin (r+2) => E t i.val) ∈ H) := by
  rw [AnalyticSet] at ha
  rcases ha with h | ⟨e,ce,re⟩
  · subst H
    exact ⟨fun _ _ => x,continuous_const,fun _ _ => rfl,fun _ h => (notMem_empty _ h).elim,
      fun h => (not_nonempty_empty h).elim⟩
  · refine ⟨fun t i => e t (wrap r i), continuous_pi fun i => (continuous_apply _).comp ce,
      fun t i => congrArg (e t) (Fin.ext (Nat.mod_mod _ _)),?_,?_⟩
    · rw [← re]
      rintro _ ⟨t,rfl⟩
      exact ⟨t,fun _ => rfl⟩
    · intro _ t
      rw [← re]
      exact ⟨t,funext fun i => congrArg (e t) (Fin.ext (Nat.mod_eq_of_lt i.isLt).symm)⟩

abbrev Fan (a : ℕ → ℕ) := ∀ n, Fin (a n+2)

def forkAt {a : ℕ → ℕ} (s : ℕ → Fan a) (m : ℕ) (i : Fin (a m+2)) (x : Fan a) :
    Fan a := fun j => if j < m then s m j else Function.update x m i j

def TreeHom [TopologicalSpace X] (H : ℕ → ∀ r : ℕ, Set (Fin (r+2) → X)) : Prop :=
  ∃ (a : ℕ → ℕ) (s : ℕ → Fan a) (φ : Fan a → X), Continuous φ ∧
    (∀ l (x : Fan a), ∃ n ≥ l, ∀ j < l, s n j = x j) ∧
    ∀ m x, (fun i => φ (forkAt s m i x)) ∈ H m (a m)

def toBaire {a : ℕ → ℕ} (x : Fan a) : Baire := fun j => (x j).val

theorem hyper_alternative [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] (H : ℕ → ∀ r : ℕ, Set (Fin (r+2) → X))
    (ana : ∀ m r, AnalyticSet (H m r)) : HyperCover H ∨ TreeHom H := by
  classical
  refine or_iff_not_imp_left.mpr fun nc => ?_
  obtain ⟨x⟩ : Nonempty X := by
    by_contra! h
    exact nc ⟨fun _ => ∅,fun _ => 0,fun _ => MeasurableSet.empty,
      fun x => isEmptyElim x, fun _ r t _ all => notMem_empty _ (all 0)⟩
  choose e ce mod reach valid using fun m r => decode_edges x r (ana m r)
  obtain ⟨s,rich⟩ := rich_baire
  have hx := (MeasurableSet.univ (α := X)).analyticSet
  rw [AnalyticSet] at hx
  obtain ⟨v,cv,onto⟩ := hx.resolve_left (show (univ : Set X).Nonempty from ⟨x,mem_univ x⟩).ne_empty
  obtain ⟨B,mb,⟨x,hx⟩,stable⟩ := hyper_stable H ana nc v e (treeBranch s)
  obtain ⟨z,rfl⟩ := show x ∈ range v from onto.symm ▸ mem_univ x
  have extend (a n p q) (hc : hyperConfig v e (treeBranch s) a n p q B) :
      ∃ r, (H n r).Nonempty ∧ ∃ p' q',
        hyperConfig v e (treeBranch s) (Function.update a n r) (n+1) p' q' B ∧
        (∀ x j, j < n → p' x j = p x j) ∧
        ∀ m < n, ∀ x j, j < n → q' m x j = q m x j := by
    let S := hyperHeads v e (treeBranch s) a n p q B (s n)
    have hS := hyperHeads_analytic cv ce (treeBranch s) a n p q mb (s n)
    have bad : ¬ HyperIndependent (H n) S := by
      intro ind
      obtain ⟨p',q',hc',hp,hq⟩ := stable a n p q
        ⟨p,q,hc,fun _ => rfl,fun _ _ _ => rfl⟩ n S hS ind
      have inc : hyperConfig v e (treeBranch s) a n p' q' B :=
        ⟨hc'.1,hc'.2.1,fun y => (hc'.2.2.1 y).1,hc'.2.2.2⟩
      exact (hc'.2.2.1 (s n)).2 ⟨p',q',inc,hp,hq,rfl⟩
    unfold HyperIndependent at bad
    push Not at bad
    obtain ⟨r,t,ht,hts⟩ := bad
    obtain ⟨w,hw⟩ := reach n r t ht
    exact ⟨r,⟨t,ht⟩,hyper_glue r w (fun i => by rw [hw]; exact hts _) (mod n r w)⟩
  obtain ⟨a,φ,cφ,ok,cong,hom⟩ :=
    hyper_path v e cv ce s B (fun m r => (H m r).Nonempty) ⟨z,hx⟩ extend
  let w : ℕ → Fan a := fun n j => wrap (a j) (s n j)
  have cb : Continuous (toBaire (a := a)) := continuous_pi fun j =>
    continuous_of_discreteTopology.comp (continuous_apply j)
  refine ⟨a,w,φ ∘ toBaire,cφ.comp cb,?_,?_⟩
  · intro l y
    obtain ⟨n,hn,h⟩ := rich l (toBaire y)
    refine ⟨n,hn,fun j hj => Fin.ext ?_⟩
    change s n j % (a j+2) = (y j).val
    rw [h j hj]
    exact Nat.mod_eq_of_lt (y j).isLt
  · intro m y
    obtain ⟨t,ht⟩ := hom m (toBaire y)
    convert valid m (a m) (ok m) t using 1
    funext i
    rw [congrFun ht i.val]
    apply cong
    intro j
    rcases lt_trichotomy j m with lt | rfl | gt
    · simp [toBaire,forkAt,treeBranch,lt,w,wrap]
    · simp [toBaire,forkAt,treeBranch]
    · simp [toBaire,forkAt,treeBranch,not_lt.mpr gt.le,gt.ne']

end InvariantsUniversality.ProductsAndOrbit931
