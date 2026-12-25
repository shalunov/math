import Repeat
import Replace
import Relabel
import Multiplicity
import Simultaneous

namespace IU.Ch5
variable {M I : Type} {T : Theory M I}

abbrev Rows (T : Theory M I) := ∀ i, ℕ → Component T i

def Jump {i : I} (x y : ℕ → Component T i) : Prop :=
  (∀ n, ∃ m, LocIso (x n) (y m)) ∧ (∀ m, ∃ n, LocIso (x n) (y m))

def ProductJump (x y : Rows T) := ∀ i, Jump (x i) (y i)

/-- A row-wise comparison is exactly a label-preserving matching of all
the classes after repeating each term infinitely often. -/
theorem match_repetitions (x y : Rows T) :
    ProductJump x y ↔ ∃ e : (I × ℕ) ≃ (I × ℕ), (∀ j, j.1 = (e j).1) ∧
      ∀ j, LocIso (repeatCopies x j.1 j.2) (repeatCopies y (e j).1 (e j).2) := by
  have h := repeatCopies_iff (fun (i : I) (a b : Component T i) => LocIso a b) x y
  refine h.trans ?_
  constructor
  · intro hm
    choose d hd using hm
    exact ⟨(Equiv.refl I).prodShear d, fun _ => rfl, fun j => hd j.1 j.2⟩
  · rintro ⟨e,he,hj⟩ i
    let d (n : ℕ) := (e (i,n)).2
    have ed (n : ℕ) : e (i,n) = (i,d n) := Prod.ext (he (i,n)).symm rfl
    have hbij : Function.Bijective d := by
      constructor
      · intro n m hnm
        have hh : e (i,n) = e (i,m) := by rw [ed n,ed m,hnm]
        exact congrArg Prod.snd (e.injective hh)
      · intro m
        obtain ⟨⟨j,n⟩,hn⟩ := e.surjective (i,m)
        have eq : j = i := (he (j,n)).trans (congrArg Prod.fst hn)
        subst j
        exact ⟨n,congrArg Prod.snd hn⟩
    refine ⟨Equiv.ofBijective d hbij,fun n => ?_⟩
    have k := hj (i,n)
    rw [ed] at k
    exact k

/-- The product of jumps reduces to isomorphism on models enumerated by ℕ.
The reference model is constructed from the separate multiplicity demands. -/
theorem product_jump [Countable I] [Infinite M] (rich : Rich T) (many : ∀ i, Many T i) :
    ∃ F : Rows T → Models T ℕ, Measurable F ∧
      ∀ x y, ProductJump x y ↔ Isomorphic (F x) (F y) := by
  obtain ⟨A,h,hB⟩ := simultaneous T fun i => (many_iff rich i).mp (many i)
  let D : Reference T (I × ℕ) :=
    { A with lab := Prod.fst, mark := fun j => (A.mark j).trans (congrArg some (h j.1 j.2)) }
  obtain ⟨F,hF,_,hiso⟩ := D.replace rich
  obtain ⟨e⟩ := D.enumeration hB
  obtain ⟨G,hG,hout⟩ := renumber T e
  let r : Rows T → D.Input := fun x j => repeatCopies x j.1 j.2
  have hr : Measurable r := Measurable.of_eval fun j =>
    ((measurable_pi_apply j.2).comp (measurable_pi_apply j.1)).comp measurable_repeatCopies
  refine ⟨G ∘ F ∘ r, hG.comp (hF.comp hr), fun x y => ?_⟩
  exact (match_repetitions x y).trans ((hiso (r x) (r y)).symm.trans
    (hout (F (r x)) (F (r y))).symm)

/-- The single-type instance, with no choice of parameters or uniformity
assumption on the infinitely many copies. -/
theorem one_jump {S : Theory M Unit} [Infinite M] (rich : Rich S) (many : Many S ()) :
    ∃ F : (ℕ → Component S ()) → Models S ℕ, Measurable F ∧
      ∀ x y, Jump x y ↔ Isomorphic (F x) (F y) := by
  obtain ⟨F,hF,hr⟩ := product_jump rich (fun i => by cases i; exact many)
  let r : (ℕ → Component S ()) → Rows S := fun x _ => x
  have mr : Measurable r := Measurable.of_eval fun _ => measurable_id
  refine ⟨F ∘ r, hF.comp mr, fun x y => Iff.trans ?_ (hr (r x) (r y))⟩
  exact ⟨fun h _ => h,fun h => h ()⟩

end IU.Ch5

#print axioms IU.Ch5.match_repetitions
#print axioms IU.Ch5.product_jump
#print axioms IU.Ch5.one_jump
