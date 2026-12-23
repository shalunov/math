module
public import AntonyanSmallScalarBasisExact

@[expose] public section
open Set Function Filter Cardinal
open scoped Topology Classical Cardinal
universe u v
namespace IU.FixedGroupHosts
noncomputable section

abbrev Modulus := ℕ → ℕ

def DomSet (D : Set Modulus) : Prop :=
  ∀ f : Modulus, ∃ g ∈ D, ∀ᶠ n in atTop, f n ≤ g n

def dominatingNumber : Cardinal.{0} := sInf {k | ∃ D : Set Modulus, Cardinal.mk D = k ∧ DomSet D}

theorem dominatingNumber_attained : ∃ D : Set Modulus, Cardinal.mk D = dominatingNumber ∧ DomSet D := by
  change dominatingNumber ∈ {k | ∃ D : Set Modulus, Cardinal.mk D = k ∧ DomSet D}
  apply csInf_mem
  exact ⟨Cardinal.mk (Set.univ : Set Modulus),Set.univ,rfl,fun f => ⟨f,trivial,Eventually.of_forall fun _ => le_rfl⟩⟩

theorem dominatingNumber_le (D : Set Modulus) (hD : DomSet D) : dominatingNumber ≤ Cardinal.mk D :=
  csInf_le (OrderBot.bddBelow _) ⟨D,rfl,hD⟩

def diagonalModulus (f : ℕ → Modulus) (n : ℕ) : ℕ :=
  (Finset.range (n+1)).sup (fun i => f i n)

theorem diagonalModulus_controls (f : ℕ → Modulus) (i : ℕ) :
    ∀ᶠ n in atTop, f i n ≤ diagonalModulus f n := by
  filter_upwards [eventually_ge_atTop i] with n hn
  exact Finset.le_sup (f := fun j => f j n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

theorem dominatingNumber_uncountable : ℵ₀ < dominatingNumber := by
  by_contra! h
  obtain ⟨D,hcard,hD⟩ := dominatingNumber_attained
  have hc : D.Countable := Cardinal.mk_le_aleph0_iff.mp (hcard.trans_le h)
  obtain ⟨v,hv,_⟩ := hD (fun _ => 0)
  obtain ⟨d,hd⟩ := hc.exists_eq_range ⟨v,hv⟩
  obtain ⟨g,hg,hg'⟩ := hD (fun n => diagonalModulus d n + 1)
  rw [hd] at hg
  obtain ⟨i,rfl⟩ := hg
  obtain ⟨n,hn,hni⟩ := (hg'.and (diagonalModulus_controls d i)).exists
  omega

theorem dominatingNumber_index_le {I : Type u} (m : I → Modulus)
    (h : ∀ f : Modulus, ∃ i, ∀ᶠ n in atTop, f n ≤ m i n) :
    Cardinal.lift.{u} dominatingNumber ≤ Cardinal.mk I := by
  have hD : DomSet (Set.range m) := by
    intro f
    obtain ⟨i,hi⟩ := h f
    exact ⟨m i,Set.mem_range_self i,hi⟩
  exact (Cardinal.lift_le.mpr (dominatingNumber_le _ hD)).trans (by simpa using (Cardinal.mk_range_le_lift (f:=m)))

def FiniteModifications (p : Modulus) := {r : Modulus | ∀ᶠ n in atTop, r n = p n}

theorem finiteModifications_countable (p : Modulus) : (FiniteModifications p).Countable := by
  let g (q : Σ k : ℕ, Fin k → ℕ) : Modulus := fun n => if h:n<q.1 then q.2 ⟨n,h⟩ else p n
  have hh : FiniteModifications p ⊆ Set.range g := by
    intro r hr
    obtain ⟨N,hN⟩ := eventually_atTop.mp hr
    refine ⟨⟨N,fun i => r i.val⟩,?_⟩
    funext n
    by_cases h : n<N
    · simp [g,h]
    · simp [g,h,hN n (Nat.le_of_not_gt h)]
  exact (Set.countable_range g).mono hh

def PointDomSet (D : Set Modulus) : Prop :=
  ∀ f : Modulus, ∃ g ∈ D, ∀ n, f n ≤ g n

theorem pointwise_dominating_menu : ∃ D : Set Modulus, Cardinal.mk D ≤ dominatingNumber ∧ PointDomSet D := by
  obtain ⟨D,hcard,hD⟩ := dominatingNumber_attained
  let E := ⋃ g : D, FiniteModifications g.val
  refine ⟨E,?_,?_⟩
  · have hb (g : D) : Cardinal.mk (FiniteModifications g.val) ≤ ℵ₀ :=
      Cardinal.mk_le_aleph0_iff.mpr (finiteModifications_countable _)
    exact (Cardinal.mk_iUnion_le _).trans ((mul_le_mul' hcard.le (ciSup_le' hb)).trans_eq
      (Cardinal.mul_eq_left dominatingNumber_uncountable.le dominatingNumber_uncountable.le Cardinal.aleph0_ne_zero))
  · intro f
    obtain ⟨g,hg,hfg⟩ := hD f
    let r (n : ℕ) := max (f n) (g n)
    have hr : r ∈ FiniteModifications g := hfg.mono fun n hn => max_eq_right hn
    exact ⟨r,Set.mem_iUnion.mpr ⟨⟨g,hg⟩,hr⟩,fun _ => le_max_left _ _⟩

theorem countable_menu_eventual_bound {I : Type u} [Countable I] (f : I → Modulus) :
    ∃ p : Modulus, ∀ i, ∀ᶠ n in atTop, f i n ≤ p n := by
  let _ : Encodable I := Encodable.ofCountable I
  let g (n : ℕ) := match Encodable.decode (α := I) n with
    | some i => f i
    | none => fun _ => 0
  refine ⟨diagonalModulus g,fun i => ?_⟩
  have h := diagonalModulus_controls g (Encodable.encode i)
  simpa only [g,Encodable.encodek] using h

#print axioms dominatingNumber_attained
#print axioms pointwise_dominating_menu
end
end IU.FixedGroupHosts
