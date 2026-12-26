import Cat922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

namespace Compact

open Set Filter Topology
open TypicalConstantSelection (Tree Duo body body_closed Safe Realized safe_bounds
  realized_safe avoid_complement trace2 Allowed Next RankIndex Rules Viable next_wf
  keep_realized safe_allowed choose_path rules_exist)

def represents (T : Tree) (A : Set X) :=
  ∀ x, x ∈ A ↔ ∃ w : X, (x,w) ∈ body T

def window (T : Tree) (a : Duo) :=
  {x : X | ∃ w, (x,w) ∈ body T ∧ pref x a.1.length = a.1 ∧ pref w a.2.length = a.2}

def paths (B : S → Prop) : Set X := {x | ∀ n, B (pref x n)}

def restricted (T H : Tree) : Tree := fun a => T a ∧ H a

def obstruction (T V : Tree) : Prop :=
  ∃ H : Tree, H ([],[]) ∧ ∀ a, H a → ¬Safe V (Realized (restricted T H) a.1 a.2)

def inhabitedTest (T V : Tree) : Prop :=
  ∃ u v, WellFounded (Next T V u v) ∧
    ∀ R : RankIndex → Prop, Rules T V u v R → Viable (Allowed R) []

variable {A : Set X} {T V : Tree}

theorem paths_compact {B : S → Prop} (h : Safe V B) : IsCompact (paths B) := by
  choose d hd using safe_bounds h
  apply (isCompact_pi_infinite (fun i => (Set.finite_Iic (d i)).isCompact)).of_isClosed_subset
  · have e : paths B = (fun x : X => (x,x)) ⁻¹' body (fun p => B p.1) := rfl
    rw [e]
    exact (body_closed _).preimage (continuous_id.prodMk continuous_id)
  intro x hx k
  have g := hd k (pref x (k+1)) (len _ _) (hx _)
  rwa [get x (Nat.lt_succ_self k)] at g

theorem shrink_open {U : Set (X × X)} {p : X × X} (ho : IsOpen U) (hp : p ∈ U) :
    ∃ n, ∀ x w, pref x n = pref p.1 n → pref w n = pref p.2 n → (x,w) ∈ U := by
  obtain ⟨B,C,hB,hC,hx,hw,h⟩ := isOpen_prod_iff.mp ho _ _ hp
  obtain ⟨i,hi⟩ := TypicalConstantSelection.patch (hB.mem_nhds hx)
  obtain ⟨j,hj⟩ := TypicalConstantSelection.patch (hC.mem_nhds hw)
  refine ⟨max i j,fun x w e f => h ⟨hi ?_,hj ?_⟩⟩
  · exact PiNat.mem_cylinder_iff.mpr fun k l => TypicalConstantSelection.pref_eq.mp e k
      (l.trans_le (le_max_left _ _))
  exact PiNat.mem_cylinder_iff.mpr fun k l => TypicalConstantSelection.pref_eq.mp f k
    (l.trans_le (le_max_right _ _))

theorem small_window (hk : IsSigmaCompact A) (hn : represents V Aᶜ)
    (sub : ∀ p ∈ body T, p.1 ∈ A) (ne : (body T).Nonempty) :
    ∃ p ∈ body T, ∃ n, Safe V (Realized T (pref p.1 n) (pref p.2 n)) := by
  obtain ⟨K,hK,he⟩ := hk
  let : Nonempty (body T) := ne.to_subtype
  let := (body_closed T).isCompletelyMetrizableSpace
  let F := fun i => (fun p : body T => p.val.1) ⁻¹' K i
  have all : ⋃ i, F i = univ := by
    rw [← preimage_iUnion,he]
    exact eq_univ_of_forall fun p => sub p.val p.property
  obtain ⟨i,p,hp⟩ := nonempty_interior_of_iUnion_of_closed (f := F)
    (fun i => (hK i).isClosed.preimage continuous_subtype_val.fst) all
  obtain ⟨U,ho,hu⟩ := isOpen_induced_iff.mp (isOpen_interior (s := F i))
  rw [← hu] at hp
  obtain ⟨n,e⟩ := shrink_open (p := p.val) ho hp
  refine ⟨p.val,p.property,n,realized_safe hn (hK i) (he ▸ subset_iUnion K i) ?_⟩
  rintro x ⟨w,h,ha,hb⟩
  have a : (⟨(x,w),h⟩ : body T) ∈ Subtype.val ⁻¹' U :=
    e x w (by simpa [pref,TypicalConstantSelection.pref] using ha)
      (by simpa [pref,TypicalConstantSelection.pref] using hb)
  rw [hu] at a
  exact (show (⟨(x,w),h⟩ : body T) ∈ F i from interior_subset a)

theorem no_obstruction (ht : represents T A) (hn : represents V Aᶜ)
    (hk : IsSigmaCompact A) : ¬obstruction T V := by
  rintro ⟨H,h0,h⟩
  have g : (body (restricted T H)).Nonempty := by
    by_contra f
    apply h _ h0
    intro m x y a
    obtain ⟨u,v,hu,_⟩ := (a 0).2
    exact f ⟨(u,v),hu⟩
  obtain ⟨p,hp,n,hs⟩ := small_window hk hn
    (fun p he => (ht _).mpr ⟨p.2,fun j => (he j).1⟩) g
  exact h _ (hp n).2 hs

def small (A B : Set X) := ∃ K, IsSigmaCompact K ∧ B ⊆ K ∧ K ⊆ A

theorem add_compact {U K : Set X} (g : IsSigmaCompact U) (h : IsCompact K) :
    IsSigmaCompact (U ∪ K) := by
  obtain ⟨V,hV,rfl⟩ := g
  exact ⟨fun i => V i ∪ K,fun i => (hV i).union h,by rw [iUnion_union]⟩

theorem obstruction_of_not_sigma (ht : represents T A) (hn : represents V Aᶜ)
    (hk : ¬IsSigmaCompact A) : obstruction T V := by
  let H := fun a => ¬ small A (window T a)
  have f (a : Duo) : ∃ K, IsSigmaCompact K ∧ K ⊆ A ∧ (¬H a → window T a ⊆ K) := by
    by_cases h : H a
    · exact ⟨∅,isSigmaCompact_empty,empty_subset _,fun e => (e h).elim⟩
    obtain ⟨K,hK,hsub,g⟩ := not_not.mp h
    exact ⟨K,hK,g,fun _ => hsub⟩
  choose K hK hs hc using f
  refine ⟨H,?_,?_⟩
  · rintro ⟨B,hB,g,h⟩
    have e : A ⊆ B := by
      intro x hx
      obtain ⟨w,hw⟩ := (ht x).mp hx
      exact g ⟨w,hw,rfl,rfl⟩
    exact hk ((Set.Subset.antisymm h e) ▸ hB)
  intro a ha safe
  apply ha
  refine ⟨_,add_compact (isSigmaCompact_iUnion K hK) (paths_compact safe),?_,
    union_subset (iUnion_subset hs) (fun _ h => avoid_complement hn safe h)⟩
  rintro x ⟨w,hb,hu,hv⟩
  by_cases g : ∀ i, H (trace2 x w i)
  · exact .inr fun n => ⟨x,w,fun i => ⟨hb i,g i⟩,hu,hv,by simp [pref,TypicalConstantSelection.pref]⟩
  obtain ⟨i,hi⟩ := not_forall.mp g
  exact .inl (mem_iUnion.mpr ⟨_,hc _ hi ⟨w,hb,by simp [pref,trace2,TypicalConstantSelection.pref],
    by simp [pref,trace2,TypicalConstantSelection.pref]⟩⟩)

theorem nonempty_test (ht : represents T A) (hn : represents V Aᶜ)
    (hk : IsSigmaCompact A) : A.Nonempty ↔ inhabitedTest T V := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨w,hw⟩ := (ht x).mp hx
    obtain ⟨p,hp,n,hs⟩ := small_window hk hn (T := T)
      (fun a ha => (ht _).mpr ⟨a.2,ha⟩) ⟨(x,w),hw⟩
    have wf := next_wf hs
    refine ⟨_,_,wf,fun R hr i => ⟨pref p.1 i,List.nil_prefix,(len _ _).ge,fun j hj => ?_⟩⟩
    rw [len] at hj
    rw [take _ hj]
    exact keep_realized wf hr ⟨p.1,p.2,hp,by simp [pref,TypicalConstantSelection.pref],
      by simp [pref,TypicalConstantSelection.pref],by simp [pref,TypicalConstantSelection.pref]⟩
  rintro ⟨u,v,h,g⟩
  obtain ⟨R,hR⟩ := rules_exist h
  have s := safe_allowed h hR
  obtain ⟨y,hy,_⟩ := choose_path s (g R hR)
  exact ⟨y,avoid_complement hn s hy⟩

theorem criterion (ht : represents T A) (hn : represents V Aᶜ) :
    A.Nonempty ∧ IsSigmaCompact A ↔ ¬ obstruction T V ∧ inhabitedTest T V := by
  refine ⟨fun h => ⟨no_obstruction ht hn h.2,(nonempty_test ht hn h.2).mp h.1⟩,fun h => ?_⟩
  have g := of_not_not (mt (obstruction_of_not_sigma ht hn) h.1)
  exact ⟨(nonempty_test ht hn g).mpr h.2,g⟩

end Compact
end IU922
