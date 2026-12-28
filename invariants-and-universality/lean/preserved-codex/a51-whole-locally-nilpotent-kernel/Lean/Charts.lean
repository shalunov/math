module

public import Sew

/-!
Transfer arbitrary local layer choices to Borel choices on separated
patches. The finite code records group labels. A point may have many
labels, and a chain can be lifted using any available label per visit.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box

open Classical Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] {D S T U V B : Set G}
  {A Y Z : Set X} {x y z : X} {q : ℕ} {E : X → X → Prop}

def Patch (B : Set G) (x : X) := {y | Step (B^2) x y}

def Local (S D U B : Set G) (x : X) (q : ℕ) :=
  ∃ W : Fin q → Set X, (∀ j, Tight (D^11) U (Patch B x ∩ W j)) ∧
    Visible U (Chain (Guide S D) (remaining (Patch B x) W))

abbrev Tags (B : Set G) := ↥(B^2 : Set G)

def tagRel (B : Set G) (E : X → X → Prop) (x : X) (a b : Tags B) :=
  E (a.val • x) (b.val • x)

def obey {I : Type*} (e u : I → I → Prop) (W : Set I) :=
  ∀ i j, Chain e W i j → u i j

def fits (S D U B : Set G) (x : X) (W : Fin q → Set (Tags B)) :=
  (∀ j, obey (tagRel B (Step (D^11)) x) (tagRel B (Step U) x) (W j)) ∧
    obey (tagRel B (Guide S D) x) (tagRel B (Step U) x) (remaining univ W)

theorem localFits (p : Local S D U B x q) : ∃ W : Fin q → Set (Tags B), fits S D U B x W := by
  obtain ⟨W,h,t⟩ := p
  let f := fun i : Tags B => i.val • x
  have m (i) : f i ∈ Patch B x := ⟨_,i.property,rfl⟩
  refine ⟨fun j => f ⁻¹' W j,fun j _ _ u => ?_,fun _ _ u => ?_⟩
  · exact h j (chain_reach (u.map f (fun i a => ⟨m i,a⟩) (fun _ _ _ _ e => e)))
  exact t (u.map f (fun i a => remaining_iff.mpr ⟨m i,(remaining_iff.mp a).2⟩)
    (fun _ _ _ _ e => e))

theorem patchDisjoint (b : Test B) (d : D ⊆ B) (sep : Indep (Adj (B^30)) Z)
    (u : x ∈ Z) (v : y ∈ Z) {l r : X} (s : l ∈ Patch B x) (t : r ∈ Patch B y)
    (e : Step (D^11) l r) : x = y :=
  sep.eq u v (smallerStep b (stepAdd (stepAdd s (toStep e d)) (Step.symm t (b.pow _))) (by decide))

theorem patchLift (b : Test B) (d : D ⊆ B) (sep : Indep (Adj (B^30)) Z)
    (outer : ∀ x y, E x y → Step (D^11) x y)
    {W : X → Set (Tags B)}
    (cover : ∀ x ∈ A, ∃ z ∈ Z, ∃ i ∈ W z, i.val • z = x)
    (ok : ∀ z ∈ Z, obey (tagRel B E z) (tagRel B (Step U) z) (W z)) :
    Visible U (Chain E A) := by
  intro x y path
  obtain ⟨z,hz,i,hi,rfl⟩ := cover _ path.left
  have p : ∃ j, Chain (tagRel B E z) (W z) i j ∧ j.val • z = y := by
    induction path with
    | refl => exact ⟨i,.refl hi,rfl⟩
    | tail _ e h ih =>
      obtain ⟨l,w,rfl⟩ := ih
      obtain ⟨z',hz',j,v,rfl⟩ := cover _ h
      have eq := patchDisjoint b d sep hz hz' ⟨_,l.property,rfl⟩ ⟨_,j.property,rfl⟩ (outer _ _ e)
      obtain rfl := eq
      exact ⟨j,w.tail e v,rfl⟩
  obtain ⟨j,h,rfl⟩ := p
  exact ok z hz i j h

variable [MeasurableSpace X] [StandardBorelSpace X] [Countable G]

omit [StandardBorelSpace X] in
theorem tagBorel (ha : BorelAction G X) (h : BorelRel E) (b : Test B) :
    Fibers (tagRel B E) := by
  have : Finite (Tags B) := (b.pow 2).fin.to_subtype
  apply Ordered.bundle
  intro i
  apply Ordered.bundle
  intro j u
  exact ((h.pull (ha i.val) (ha j.val)).iff (borel_const u)).congr fun _ => propext_iff.symm

omit [StandardBorelSpace X] [Countable G] in
theorem testFibers {I : Type*} [Countable I] {f : X → I} (h : Fibers f) (P : I → Prop) :
    Borel fun x => P (f x) :=
  (borel_ex fun i => (h i).and (borel_const (P i))).congr fun _ => by simp

theorem fitsBorel (ha : BorelAction G X) (b : Test B) (W : Fin q → Set (Tags B)) :
    Borel (fun x : X => fits S D U B x W) := by
  have : Finite (Tags B) := (b.pow 2).fin.to_subtype
  have a := tagBorel ha (ha.step U) b
  have e := tagBorel ha (ha.step (D^11)) b
  have g := tagBorel ha (show BorelRel (Guide S D : X → X → Prop) from
    (ha.step _).and (ha.step _)) b
  exact (borel_all fun j => testFibers (e.pair a) (fun p => obey p.1 p.2 (W j))).and
    (testFibers (g.pair a) (fun p => obey p.1 p.2 (remaining univ W)))

theorem patchUnion (ha : BorelAction G X) (b : Test B) (hd : Test D) (d : D ⊆ B)
    (mz : MeasurableSet Z) (sep : Indep (Adj (B^30)) Z)
    (ex : ∀ x ∈ Z, Local S D U B x q) :
    ∃ W : Fin q → Set X, Pieces S D U (tube (B^2) Z) W := by
  have : Finite (Tags B) := (b.pow 2).fin.to_subtype
  have a (x) : ∃ W : Fin q → Set (Tags B), x ∈ Z → fits S D U B x W := by
    by_cases h : x ∈ Z
    · obtain ⟨W,w⟩ := localFits (ex _ h)
      exact ⟨W,fun _ => w⟩
    exact ⟨fun _ => ∅,fun u => (h u).elim⟩
  obtain ⟨f,m,w,_⟩ := Ordered.chooseCode (P := fun x W => x ∈ Z → fits S D U B x W)
    (fun W => Borel.imp mz (fitsBorel ha b W)) a
  let N (j) := {y | ∃ z ∈ Z, ∃ i ∈ f z j, i.val • z = y}
  refine ⟨N,?_,?_,?_⟩
  · intro j
    have h : BorelRel (fun y z : X => z ∈ Z ∧ ∃ i ∈ f z j, i.val • z = y) :=
      Borel.and (measurable_snd mz) (borel_ex fun i =>
        ((testFibers m (fun v => i ∈ v j)).comp measurable_snd).and
          (borel_equal.pull ((ha i.val).comp measurable_snd) measurable_fst))
    refine ha.ex_orbit (p := fun y z => z ∈ Z ∧ ∃ i ∈ f z j, i.val • z = y)
      measurable_id h ?_
    rintro _ z ⟨_,i,_,rfl⟩
    exact ⟨i.val⁻¹,inv_smul_smul _ _⟩
  · intro j x y p
    exact patchLift b d sep (fun _ _ t => t) (W := fun z => f z j)
      (fun _ h => h) (fun z hz => (w z hz).1 j) (reach_chain p)
  intro x y p
  refine patchLift b d sep (E := Guide S D) (fun _ _ e => smallerStep hd e.1 (by decide))
    (W := fun z => remaining univ (f z)) ?_ (fun z hz => (w z hz).2) p
  intro x hx
  obtain ⟨⟨z,hz,i,hi,rfl⟩,u⟩ := remaining_iff.mp hx
  exact ⟨z,hz,⟨i,hi⟩,remaining_iff.mpr ⟨mem_univ _,fun j v => u j ⟨z,hz,_,v,rfl⟩⟩,rfl⟩

end Weiss.Box
