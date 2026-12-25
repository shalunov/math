import HostStructures
import IUGregoryPrintedFirstJumpConditionalThreeArms
import Mathlib.SetTheory.Cardinal.SchroederBernstein

open Set Function MeasureTheory
open scoped Classical

namespace InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.GregoryFragment Scott
noncomputable section
universe u
variable {X : Type u}

/-- Equality of the sets of classes listed by the two sequences. -/
def hostJump (F : Setoid X) : Setoid (ℕ → X) where
  r x y := (∀ i, ∃ j, F.r (x i) (y j)) ∧ (∀ i, ∃ j, F.r (y i) (x j))
  iseqv := by
    have step (x y z : ℕ → X) (h : ∀ i, ∃ j, F.r (x i) (y j))
        (k : ∀ j, ∃ l, F.r (y j) (z l)) : ∀ i, ∃ l, F.r (x i) (z l) := by
      intro i
      obtain ⟨j,hj⟩ := h i
      obtain ⟨l,hl⟩ := k j
      exact ⟨l,F.trans hj hl⟩
    exact ⟨fun _ => ⟨fun i => ⟨i,F.refl _⟩,fun i => ⟨i,F.refl _⟩⟩,
      fun h => h.symm, fun h k => ⟨step _ _ _ h.1 k.1, step _ _ _ k.2 h.2⟩⟩

theorem jump_borel [MeasurableSpace X] (F : Setoid X)
    (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) :
    MeasurableSet {p : (ℕ → X) × (ℕ → X) | (hostJump F).r p.1 p.2} := by
  have h : MeasurableSet {p : (ℕ → X) × (ℕ → X) | ∀ i, ∃ j, F.r (p.1 i) (p.2 j)} :=
    allB fun i => exB fun j => by
      have m : Measurable (fun p : (ℕ → X) × (ℕ → X) => (p.1 i,p.2 j)) :=
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd)
      exact m mF
  exact h.inter (h.preimage measurable_swap)

namespace JumpDiagram

/-- Components are indexed by a listed row and a repetition number. -/
private abbrev Component := ℕ × ℕ

private def address : ℕ ≃ Component × ℕ :=
  ((Nat.pairEquiv.prodCongr (Equiv.refl ℕ)).trans Nat.pairEquiv).symm

private def put (c : Component) (i : ℕ) := address.symm (c,i)
private def tag (v : ℕ) := (address v).1
private def slot (v : ℕ) := (address v).2

@[local simp] private theorem tag_put (c : Component) (i : ℕ) : tag (put c i) = c := by
  simp [tag,put]

@[local simp] private theorem slot_put (c : Component) (i : ℕ) : slot (put c i) = i := by
  simp [slot,put]

@[local simp] private theorem put_slot (v : ℕ) : put (tag v) (slot v) = v := by
  simp [put,tag,slot]

/-- At bit zero, a nonempty tuple reports whether all entries are in
the same component. At positive bits, the head specifies the component
and the tail supplies the original tuple, including a possible empty tuple. -/
private def code (M : X → Diagram) (x : ℕ → X) : Diagram
  | [] => fun _ => false
  | a :: t => if ∀ b ∈ t, tag b = tag a then
      fun n => match n with
        | 0 => true
        | k+1 => M (x (tag a).1) (t.map slot) k
    else fun _ => false

private theorem code_measurable [MeasurableSpace X] (M : X → Diagram) (mM : Measurable M) :
    Measurable (code M) := by
  refine measurable_pi_iff.mpr fun t => measurable_pi_iff.mpr fun n => ?_
  cases t with
  | nil => exact measurable_const
  | cons a t =>
    by_cases h : ∀ b ∈ t, tag b = tag a
    · cases n with
      | zero =>
        simp only [code, ite_eq_left h]
        exact measurable_const
      | succ n =>
        simp only [code, ite_eq_left h]
        exact (measurable_pi_apply n).comp ((measurable_pi_apply (t.map slot)).comp
          (mM.comp (measurable_pi_apply (tag a).1)))
    · simp only [code, ite_eq_right h]
      exact measurable_const

private theorem marked (M : X → Diagram) (x : ℕ → X) (a b : ℕ) :
    code M x [a,b] 0 = true ↔ tag b = tag a := by
  by_cases h : tag b = tag a <;> simp [code,h]

private theorem local_read (M : X → Diagram) (x : ℕ → X) (c : Component) (a : ℕ)
    (t : Word) (k : ℕ) :
    code M x (put c a :: t.map (put c)) (k+1) = M (x c.1) t k := by
  have h : ∀ b ∈ t.map (put c), tag b = tag (put c a) := by
    intro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    simp
  have e : slot ∘ put c = id := funext fun i => slot_put c i
  rw [code, ite_eq_left h]
  simp only [List.map_map, e, List.map_id, tag_put]

private theorem forward (M : X → Diagram) (x y : ℕ → X)
    (e : Component ≃ Component) (h : ∀ c : Component, Isomorphic (M (x c.1)) (M (y (e c).1))) :
    Isomorphic (code M x) (code M y) := by
  choose d hd using h
  let p : ℕ ≃ ℕ := {
    toFun := fun v => put (e (tag v)) (d (tag v) (slot v))
    invFun := fun w => put (e.symm (tag w)) ((d (e.symm (tag w))).symm (slot w))
    left_inv := fun v => by simp
    right_inv := fun w => by simp }
  have tag_p (v : ℕ) : tag (p v) = e (tag v) := tag_put _ _
  have slot_p (v : ℕ) : slot (p v) = d (tag v) (slot v) := slot_put _ _
  refine ⟨p, fun t => ?_⟩
  cases t with
  | nil => rfl
  | cons a t =>
    have same : (∀ b ∈ t.map p, tag b = tag (p a)) ↔ ∀ b ∈ t, tag b = tag a := by
      simp [tag_p]
    rw [List.map_cons, code, code]
    by_cases ht : ∀ b ∈ t, tag b = tag a
    · rw [ite_eq_left ht, ite_eq_left (same.mpr ht)]
      funext n
      cases n with
      | zero => rfl
      | succ n =>
        have equal : (t.map p).map slot = (t.map slot).map (d (tag a)) := by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun v hv => by simp [slot_p, ht v hv]
        simp only [equal, tag_p, hd (tag a) (t.map slot)]
    · rw [ite_eq_right ht, ite_eq_right (mt same.mp ht)]

/-- A diagram isomorphism sends each full marked component onto a
full marked component and induces an isomorphism on its original data. -/
private theorem extract (M : X → Diagram) (x y : ℕ → X) (p : ℕ ≃ ℕ)
    (hp : ∀ t, code M x t = code M y (t.map p)) (i : ℕ) :
    ∃ j, Isomorphic (M (x i)) (M (y j)) := by
  let c : Component := (i,0)
  let d := tag (p (put c 0))
  have same (v : ℕ) : tag (p v) = d ↔ tag v = c := by
    have h := congrFun (hp [put c 0,v]) 0
    change code M x [put c 0,v] 0 = code M y [p (put c 0), p v] 0 at h
    unfold d
    rw [←marked M y, ←h, marked M x, tag_put]
  let f (a : ℕ) := slot (p (put c a))
  have eq (a : ℕ) : p (put c a) = put d (f a) := by
    unfold f
    rw [← (same _).mpr (tag_put c a), put_slot]
  have inj : Injective f := by
    intro a b h
    have e := p.injective ((eq a).trans ((congrArg (put d) h).trans (eq b).symm))
    simpa only [slot_put] using congrArg slot e
  have surj : Surjective f := by
    intro b
    obtain ⟨v,hv⟩ := p.surjective (put d b)
    have hc := (same v).mp (by rw [hv,tag_put])
    refine ⟨slot v, ?_⟩
    unfold f
    rw [←hc, put_slot, hv, slot_put]
  let g := Equiv.ofBijective f ⟨inj,surj⟩
  refine ⟨d.1,g,fun t => funext fun n => ?_⟩
  have map : (t.map (put c)).map p = (t.map g).map (put d) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun a _ => eq a
  have h := congrFun (hp (put c 0 :: t.map (put c))) (n+1)
  rw [List.map_cons, map, eq, local_read, local_read] at h
  exact h

private theorem permute (F : Setoid X) {x y : ℕ → X} (h : (hostJump F).r x y) :
    ∃ e : Component ≃ Component, ∀ c, F.r (x c.1) (y (e c).1) := by
  choose f hf using h.1
  choose g hg using h.2
  let lift (k : ℕ → ℕ) (c : Component) : Component := (k c.1, Nat.pairEquiv c)
  have inj (k : ℕ → ℕ) : Injective (lift k) :=
    fun _ _ he => Nat.pairEquiv.injective (congrArg Prod.snd he)
  obtain ⟨e,he,eq⟩ := Embedding.schroeder_bernstein_of_rel (inj f) (inj g)
    (fun a b => F.r (x a.1) (y b.1)) (fun a => hf a.1) (fun b => F.symm (hg b.1))
  exact ⟨Equiv.ofBijective e he,eq⟩

theorem classifiable [MeasurableSpace X] (F : Setoid X) (cls : Scott.Classifiable F) :
    Scott.Classifiable (hostJump F) := by
  obtain ⟨M,mM,red⟩ := cls
  refine ⟨code M, code_measurable M mM, fun x y => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨e,he⟩ := permute F h
    exact forward M x y e (fun c => (red _ _).mp (he c))
  · rintro ⟨p,hp⟩
    have inv (t : Word) : code M y t = code M x (t.map p.symm) := by
      rw [hp, List.map_map]
      simp
    constructor
    · intro i
      obtain ⟨j,h⟩ := extract M x y p hp i
      exact ⟨j,(red _ _).mpr h⟩
    · intro i
      obtain ⟨j,h⟩ := extract M y x p.symm inv i
      exact ⟨j,(red _ _).mpr h⟩

end JumpDiagram

/-- Classifiability is closed under equality of countable sets of classes. -/
theorem jump_classifiable [MeasurableSpace X] (F : Setoid X) (cls : Scott.Classifiable F) :
    Scott.Classifiable (hostJump F) :=
  JumpDiagram.classifiable F cls

/-- The bits of the real at a point are unary predicates at that point.
Injectivity of the printed enumerations makes equal ranges precisely
isomorphic diagrams. -/
theorem below_classifiable [MeasurableSpace X] (F : Setoid X)
    (below : PrintedInjectiveFirstJumpReduction F) : Scott.Classifiable F := by
  obtain ⟨q,mq,red⟩ := below
  let M (x : X) : Diagram := fun t => match t with
    | [i] => (q x).val i
    | _ => fun _ => false
  have m : Measurable M := by
    apply measurable_pi_iff.mpr
    rintro (_ | ⟨i,_ | ⟨_,_⟩⟩)
    · exact measurable_const
    · exact (measurable_pi_apply i).comp (measurable_subtype_coe.comp mq)
    · exact measurable_const
  refine ⟨M,m,fun x y => (red _ _).trans ⟨?_,?_⟩⟩
  · intro eq
    have hit (i : ℕ) : ∃ j, (q y).val j = (q x).val i := by
      change (q x).val i ∈ range (q y).val
      rw [←eq]
      exact mem_range_self i
    choose f hf using hit
    have inj : Injective f := fun a b h => (q x).property
      ((hf a).symm.trans ((congrArg (q y).val h).trans (hf b)))
    have surj : Surjective f := by
      intro b
      obtain ⟨a,ha⟩ := (show (q y).val b ∈ range (q x).val by rw [eq]; exact mem_range_self b)
      exact ⟨a,(q y).property ((hf a).trans ha)⟩
    let e := Equiv.ofBijective f ⟨inj,surj⟩
    refine ⟨e,?_⟩
    rintro (_ | ⟨i,_ | ⟨_,_⟩⟩)
    · rfl
    · exact (hf i).symm
    · rfl
  · rintro ⟨e,h⟩
    have he (i : ℕ) : (q x).val i = (q y).val (e i) := h [i]
    exact Set.Subset.antisymm
      (by rintro _ ⟨i,rfl⟩; exact ⟨e i,(he i).symm⟩)
      (by rintro _ ⟨j,rfl⟩; obtain ⟨i,rfl⟩ := e.surjective j; exact ⟨i,he i⟩)

end
end InvariantsUniversality.HomogeneousHost

#print axioms InvariantsUniversality.HomogeneousHost.jump_borel
#print axioms InvariantsUniversality.HomogeneousHost.jump_classifiable
#print axioms InvariantsUniversality.HomogeneousHost.below_classifiable
