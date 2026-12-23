module
public import JointGroupsFiniteEquationsExact
public import Mathlib.Order.Zorn

@[expose] public section
open scoped BigOperators Classical
universe u v
namespace IU.Root.Ch17.JointGroups
noncomputable section

def EquationFiniteConsistency {V : Type u} {A : Type v} [AddCommGroup A]
    (E : Set (Equation V A)) : Prop :=
  ∀ s : Finset (Equation V A), (↑s : Set (Equation V A)) ⊆ E →
    ∃ x : V → A, ∀ P ∈ s, SatisfiesEq x P

def pinEquation {V : Type u} {A : Type v} (w : V × A) : Equation V A :=
  (Finsupp.single w.1 1,w.2)

theorem pinEquation_iff {V : Type u} {A : Type v} [AddCommGroup A]
    (w : V × A) (x : V → A) : SatisfiesEq x (pinEquation w) ↔ x w.1 = w.2 := by
  simp [SatisfiesEq,pinEquation,evaluateCoefficients,Finsupp.sum_single_index]

def withPins {V : Type u} {A : Type v} (E : Set (Equation V A)) (P : Set (V × A)) :
    Set (Equation V A) := E ∪ pinEquation '' P

theorem withPins_mono {V : Type u} {A : Type v}
    (E : Set (Equation V A)) {P Q : Set (V × A)} (h : P ⊆ Q) :
    withPins E P ⊆ withPins E Q :=
  Set.union_subset_union_right E (Set.image_mono h)

theorem finite_cover_directed {T : Type u} {I : Type v} {D : Set I} (hD : D.Nonempty)
    (s : Finset T) (R : I → Set T) (hd : DirectedOn (fun a b => R a ⊆ R b) D)
    (h : ∀ x ∈ s, ∃ i ∈ D, x ∈ R i) :
    ∃ i ∈ D, (↑s : Set T) ⊆ R i := by
  induction s using Finset.induction_on with
  | empty =>
      obtain ⟨i,hi⟩ := hD
      exact ⟨i,hi,by simp⟩
  | insert x s hxs ih =>
      obtain ⟨i,hi,hR⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
      obtain ⟨j,hj,hx⟩ := h x (Finset.mem_insert_self _ _)
      obtain ⟨k,hk,hik,hjk⟩ := hd i hi j hj
      refine ⟨k,hk,fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hjk hx
      · exact hik (hR hy')

theorem consistency_add_one_pin {V : Type u} {A : Type v} [AddCommGroup A]
    (hPP : ∀ F : Set (PPInstance A), FinitePrefixSatisfiable F → ∃ z, ∀ P ∈ F, z ∈ P.solutions)
    {E : Set (Equation V A)} {P : Set (V × A)}
    (hEP : EquationFiniteConsistency (withPins E P)) (v : V) :
    ∃ z, EquationFiniteConsistency (withPins E (insert (v,z) P)) := by
  let I := {s : Finset (Equation V A) // (↑s : Set (Equation V A)) ⊆ withPins E P}
  choose claim hclaim using fun s : I => finite_equations_with_head s.val v
  let F := Set.range claim
  have hF : FinitePrefixSatisfiable F := by
    intro t ht
    choose sel hsel using fun T : t => ht T.property
    let big := t.attach.biUnion (fun T => (sel T).val)
    have hbig : (↑big : Set (Equation V A)) ⊆ withPins E P := by
      intro a ha
      obtain ⟨T,_,hT⟩ := Finset.mem_biUnion.mp ha
      exact (sel T).property hT
    obtain ⟨x,hx⟩ := hEP big hbig
    refine ⟨x v,fun T hT => ?_⟩
    let t' : t := ⟨T,hT⟩
    have hv : x v ∈ (claim (sel t')).solutions :=
      (hclaim (sel t') (x v)).mpr
        ⟨x,rfl,fun a ha => hx a (Finset.mem_biUnion.mpr ⟨t',Finset.mem_attach _ _,ha⟩)⟩
    have hEq : claim (sel t') = T := hsel t'
    rw [← hEq]
    exact hv
  obtain ⟨z,hz⟩ := hPP F hF
  refine ⟨z,fun s hs => ?_⟩
  have hkeep : ((↑(s.erase (pinEquation (v,z)))) : Set (Equation V A)) ⊆ withPins E P := by
    intro a ha
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp ha
    rcases hs hm with hE | ⟨w,hw,hw'⟩
    · exact Or.inl hE
    · rcases Set.mem_insert_iff.mp hw with rfl | hwP
      · exact False.elim (hne hw'.symm)
      · exact Or.inr ⟨w,hwP,hw'⟩
  let s' : I := ⟨s.erase (pinEquation (v,z)),hkeep⟩
  obtain ⟨x,hx,hsol⟩ := (hclaim s' z).mp (hz (claim s') ⟨s',rfl⟩)
  refine ⟨x,fun a ha => ?_⟩
  by_cases h : a = pinEquation (v,z)
  · rw [h]
    exact (pinEquation_iff (v,z) x).mpr hx
  · exact hsol a (Finset.mem_erase.mpr ⟨h,ha⟩)

theorem equations_compact_of_pp {V : Type u} {A : Type v} [AddCommGroup A]
    (hPP : ∀ F : Set (PPInstance A), FinitePrefixSatisfiable F → ∃ z, ∀ P ∈ F, z ∈ P.solutions)
    (E : Set (Equation V A)) (hE : EquationFiniteConsistency E) :
    ∃ x : V → A, ∀ P ∈ E, SatisfiesEq x P := by
  let T : Set (Set (V × A)) := {P | EquationFiniteConsistency (withPins E P)}
  have h0 : (∅ : Set (V × A)) ∈ T := by simpa [T,withPins] using hE
  obtain ⟨P,_,hP⟩ := zorn_subset_nonempty T (by
    intro c hc hch hn
    obtain ⟨t,ht⟩ := hn
    refine ⟨⋃₀ c,?_,fun k hk => Set.subset_sUnion_of_mem hk⟩
    intro s hs
    have hOne (a : Equation V A) (ha : a ∈ s) : ∃ q ∈ c, a ∈ withPins E q := by
      rcases hs ha with ha | ⟨w,hw,hwe⟩
      · exact ⟨t,ht,Or.inl ha⟩
      · obtain ⟨q,hq,hwq⟩ := Set.mem_sUnion.mp hw
        exact ⟨q,hq,Or.inr ⟨w,hwq,hwe⟩⟩
    obtain ⟨q,hq,hqs⟩ := finite_cover_directed ⟨t,ht⟩ s (withPins E)
      (fun a ha b hb => by
        obtain ⟨d,hd,had,hbd⟩ := hch.directedOn a ha b hb
        exact ⟨d,hd,withPins_mono E had,withPins_mono E hbd⟩) hOne
    exact hc hq s hqs) ∅ h0
  have he (v : V) : ∃ z, (v,z) ∈ P := by
    obtain ⟨z,hz⟩ := consistency_add_one_pin hPP hP.prop v
    exact ⟨z,hP.le_of_ge hz (Set.subset_insert _ _) (Set.mem_insert _ _)⟩
  choose x hx using he
  refine ⟨x,fun R hR => ?_⟩
  let s := insert R (R.1.support.image (fun v => pinEquation (v,x v)))
  have hs : (↑s : Set (Equation V A)) ⊆ withPins E P := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact Or.inl hR
    · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha'
      exact Or.inr ⟨(v,x v),hx v,rfl⟩
  obtain ⟨y,hy⟩ := hP.prop s hs
  have hval v (hv : v ∈ R.1.support) : y v = x v :=
    (pinEquation_iff (v,x v) y).mp (hy _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v,hv,rfl⟩)))
  have hEval : evaluateCoefficients R.1 x = evaluateCoefficients R.1 y := by
    unfold evaluateCoefficients Finsupp.sum
    exact Finset.sum_congr rfl (fun v hv => congrArg (fun w : A => R.1 v • w) (hval v hv).symm)
  exact hEval.trans (hy R (Finset.mem_insert_self _ _))

#print axioms equations_compact_of_pp
end
end IU.Root.Ch17.JointGroups
