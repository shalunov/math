module

public import Transfer

/-!
Finite Boolean algebras of observations are all we need for the
clopen step. The algebra itself need not be finite. Each operation
used to produce a single output inspects only finitely many inputs.

The finite greedy arguments below adapt the ideas in
BorelProof.Polynomial, in particular LocalGraph.color.
-/

@[expose] public section
noncomputable section
namespace Weiss.Window

open Classical Set
open scoped Pointwise

structure Locality (G X : Type*) [Group G] [MulAction G X] where
  good : Set X → Prop
  full : good univ
  neg : ∀ {A}, good A → good Aᶜ
  both : ∀ {A B}, good A → good B → good (A ∩ B)
  move : ∀ (g : G) {A}, good A → good {x | g • x ∈ A}
  pieces : ∀ S : Set G, S.Finite → ∃ n : ℕ, ∃ f : X → Fin n,
    (∀ j, good {x | f x = j}) ∧ ∀ x y, Adj S x y → f x ≠ f y

namespace Locality

variable {G X : Type*} [Group G] [MulAction G X] {I J : Type*}
  {S T : Set G} {A B : Set X} {d : ℕ} (L : Locality G X)

theorem empty : L.good ∅ := by simpa using L.neg L.full

theorem diff (a : L.good A) (b : L.good B) : L.good (A \ B) :=
  L.both a (L.neg b)

theorem either (a : L.good A) (b : L.good B) : L.good (A ∪ B) := by
  rw [← compl_compl (A ∪ B),compl_union]
  exact L.neg (L.both (L.neg a) (L.neg b))

theorem constant (p : Prop) : L.good { _x : X | p } := by
  by_cases hp : p
  · simpa [hp] using L.full
  simpa [hp] using L.empty

theorem someOf {p : I → X → Prop} {U : Set I} (hu : U.Finite)
    (h : ∀ i ∈ U, L.good {x | p i x}) :
    L.good {x | ∃ i ∈ U, p i x} := by
  induction U, hu using Set.Finite.induction_on with
  | empty => simpa using L.empty
  | @insert i U _ _ ih =>
    have a := L.either (h i (mem_insert i U)) (ih (fun _ hj => h _ (.inr hj)))
    convert a using 1
    ext x
    simp

theorem any [Finite I] {p : I → X → Prop} (h : ∀ i, L.good {x | p i x}) :
    L.good {x | ∃ i, p i x} := by
  simpa using L.someOf (p := p) (Set.finite_univ : (univ : Set I).Finite) (fun i _ => h i)

theorem every [Finite I] {p : I → X → Prop} (h : ∀ i, L.good {x | p i x}) :
    L.good {x | ∀ i, p i x} := by
  have n := L.neg (L.any (p := fun i x => ¬ p i x) (fun i => L.neg (h i)))
  convert n using 1
  ext x
  simp

theorem nearby (hs : S.Finite) (a : L.good A) : L.good (tube S A) := by
  have b := L.someOf (p := fun g x => g⁻¹ • x ∈ A) hs (fun g _ => L.move _ a)
  convert b using 1
  ext x
  constructor
  · rintro ⟨y,hy,g,hg,rfl⟩
    exact ⟨g,hg,by rwa [inv_smul_smul]⟩
  rintro ⟨g,hg,hx⟩
  exact ⟨_,hx,g,hg,smul_inv_smul _ _⟩

def Fib (f : X → I) := ∀ i, L.good {x | f x = i}

theorem tabulate [Finite I] {f : X → I} {g : X → J} (hf : L.Fib f)
    (key : ∀ x y, f x = f y → g x = g y) : L.Fib g := by
  intro j
  have h := L.any (p := fun i x => f x = i ∧ ∃ y, f y = i ∧ g y = j)
    (fun i => L.both (hf i) (L.constant _))
  convert h using 1
  ext x
  exact ⟨fun e => ⟨_,rfl,x,rfl,e⟩,fun ⟨_,a,y,b,c⟩ => (key x y (a.trans b.symm)).trans c⟩

theorem bundle [Finite I] {D : I → Type*} {f : (i : I) → X → D i}
    (h : ∀ i, L.Fib (f i)) : L.Fib (fun x i => f i x) := by
  intro v
  have a := L.every (p := fun i x => f i x = v i) (fun i => h i (v i))
  convert a using 1
  ext x
  exact funext_iff

theorem setValues [Finite I] {f : X → Set I}
    (h : ∀ i, L.good {x | i ∈ f x}) : L.Fib f := by
  intro v
  have pt (i : I) : L.good {x | i ∈ f x ↔ i ∈ v} := by
    by_cases hv : i ∈ v
    · simpa [hv] using h i
    simp only [hv,iff_false]
    exact L.neg (h i)
  have a := L.every pt
  convert a using 1
  ext x
  exact Set.ext_iff

/-- Choose a label using only the finite pattern of memberships. -/
theorem chooseCover [Finite I] {B : I → Set X} (b : ∀ i, L.good (B i))
    (c : ∀ x, ∃ i, x ∈ B i) : ∃ f : X → I, L.Fib f ∧ ∀ x, x ∈ B (f x) := by
  let s (x : X) := {i | x ∈ B i}
  have hs (x) : (s x).Nonempty := c x
  let f (x) := (hs x).some
  refine ⟨f,L.tabulate (f := s) (L.setValues b) ?_,fun x => (hs x).some_mem⟩
  intro x y e
  have same {u v : Set I} (hu : u.Nonempty) (hv : v.Nonempty) (eq : u = v) : hu.some = hv.some := by
    subst v
    rfl
  exact same _ _ e

/-- Greedy maximal independent set using only a finite initial coloring. -/
theorem net (hs : Test S) (a : L.good A) :
    ∃ Z ⊆ A, L.good Z ∧ Indep (Adj S) Z ∧ A ⊆ tube S Z := by
  obtain ⟨n,f,m,c⟩ := L.pieces S hs.fin
  have aux (U : Set (Fin n)) (hu : U.Finite) :
      ∃ Z ⊆ A, L.good Z ∧ Indep (Adj S) Z ∧ ∀ x ∈ A, f x ∈ U → x ∈ tube S Z := by
    induction U,hu using Set.Finite.induction_on with
    | empty => exact ⟨∅,empty_subset _,L.empty,fun _ h => h.elim,fun _ _ h => h.elim⟩
    | @insert i U _ _ ih =>
      obtain ⟨Z,s,z,ind,cov⟩ := ih
      let D := (A ∩ {x | f x = i}) \ tube S Z
      refine ⟨Z ∪ D,union_subset s (fun _ h => h.1.1),
        L.either z (L.diff (L.both a (m i)) (L.nearby hs.fin z)),?_,?_⟩
      · rintro x (hx|hx) y (hy|hy) e
        · exact ind _ hx _ hy e
        · exact hy.2 ⟨x,hx,e.1⟩
        · exact hx.2 ⟨y,hy,e.1.symm hs⟩
        · exact c _ _ e (hx.1.2.trans hy.1.2.symm)
      intro x hx hh
      by_cases t : x ∈ tube S Z
      · exact tube_mono (Subset.refl _) subset_union_left t
      rcases hh with hi|hi
      · exact hs.sub_tube _ (.inr ⟨⟨hx,hi⟩,t⟩)
      exact (t (cov x hx hi)).elim
  obtain ⟨Z,s,z,ind,cov⟩ := aux univ finite_univ
  exact ⟨Z,s,z,ind,fun x hx => cov x hx (mem_univ _)⟩

/-- Local reduction to degree plus one. -/
theorem color (hs : Test S) (a : L.good A)
    (bound : ∀ x ∈ A, AtMost {y | y ∈ A ∧ Adj S x y} d) :
    ∃ f : X → Fin (d+1), L.Fib f ∧ ∀ x ∈ A, ∀ y ∈ A, Adj S x y → f x ≠ f y := by
  induction d generalizing A with
  | zero =>
    refine ⟨fun _ => 0,fun _ => L.constant _,?_⟩
    intro x hx y hy e
    have t := bound x hx
    exact ((not_lt_of_ge t.2) ((ncard_pos t.1).mpr ⟨y,hy,e⟩)).elim
  | succ d ih =>
    obtain ⟨B,s,b,ind,maximal⟩ := L.net hs a
    have smaller (x) (hx : x ∈ A \ B) :
        AtMost {y | y ∈ A \ B ∧ Adj S x y} d := by
      obtain ⟨y,hy,e⟩ := maximal hx.1
      have fin := (bound x hx.1).1
      have lt : {z | z ∈ A \ B ∧ Adj S x z} ⊂ {z | z ∈ A ∧ Adj S x z} :=
        ⟨fun _ h => ⟨h.1.1,h.2⟩,fun inc => (inc (show y ∈ _ from
          ⟨s hy,e.symm hs,fun eq => hx.2 (eq ▸ hy)⟩)).1.2 hy⟩
      exact ⟨fin.subset lt.1,Nat.le_of_lt_succ ((ncard_lt_ncard lt fin).trans_le (bound x hx.1).2)⟩
    obtain ⟨c,hc,good⟩ := ih (L.diff a b) smaller
    let f (x : X) : Fin (d+2) := if x ∈ B then 0 else (c x).succ
    refine ⟨f,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · convert b using 1
        ext x
        simp [f]
      · convert L.both (L.neg b) (hc j) using 1
        ext x
        by_cases hx : x ∈ B <;> simp [f,hx,Ne.symm (Fin.succ_ne_zero j)]
    intro x hx y hy e
    by_cases u : x ∈ B
    · have v : y ∉ B := fun v => ind x u y v e
      simp [f,u,v,Ne.symm (Fin.succ_ne_zero (c y))]
    by_cases v : y ∈ B
    · simp [f,u,v]
    simpa [f,u,v] using good x ⟨hx,u⟩ y ⟨hy,v⟩ e

end Locality
end Weiss.Window
end
end
