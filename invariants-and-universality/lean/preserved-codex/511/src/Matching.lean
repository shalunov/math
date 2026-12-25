import Reference
import Split

namespace IU.Ch5
variable {M I J : Type} {T : Theory M I}
namespace Reference
variable (A : Reference T J)
variable {f g : J → ℕ → M}

def point (j : J) (n : ℕ) : A.Domain := Sum.inr (j,n)

theorem cases_block {u : A.Domain} {j : J} (e : A.block u = some j) :
    ∃ n, u = A.point j n := by
  rcases u with b | ⟨k,n⟩
  · contradiction
  · cases Option.some.inj e
    exact ⟨n,rfl⟩

theorem cases_rest {u : A.Domain} (e : A.block u = none) :
    ∃ b, u = Sum.inl b := by
  rcases u with b | ⟨j,n⟩
  · exact ⟨b,rfl⟩
  · contradiction

theorem type_of (hf : ∀ j, ClassModel T (A.c j) (f j)) (u : A.Domain) :
    T.tag (A.join f u) = (A.block u).map A.lab := by
  rcases u with b | ⟨j,n⟩
  · exact b.property.2
  · exact (T.invariant ((hf j).2.1 n)).trans (A.mark j)

theorem injective_join (hf : ∀ j, ClassModel T (A.c j) (f j)) :
    Function.Injective (A.join f) := by
  rintro (b|⟨j,n⟩) (d|⟨k,m⟩) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · have t := (A.inside f hf (.inl b) k).mp (h.symm ▸ (hf k).2.1 m)
    contradiction
  · have t := (A.inside f hf (.inl d) j).mp (h ▸ (hf j).2.1 n)
    contradiction
  · have e := A.distinct (T.equiv.trans (T.equiv.symm ((hf j).2.1 n))
      (show T.E (f j n) (A.c k) from by rw [show f j n = f k m from h]; exact (hf k).2.1 m))
    subst k
    rw [show n = m from (hf j).1 h]

theorem on_block (hf : ∀ j, ClassModel T (A.c j) (f j)) (u : A.Domain) (j : J) :
    T.E (A.join f u) (A.join f (A.point j 0)) ↔ A.block u = some j :=
  (Iff.intro (fun h => T.equiv.trans h ((hf j).2.1 0))
    (fun h => T.equiv.trans h (T.equiv.symm ((hf j).2.1 0)))).trans (A.inside f hf u j)

theorem lift_match (hf : ∀ j, ClassModel T (A.c j) (f j))
    (hg : ∀ j, ClassModel T (A.c j) (g j)) (e : J ≃ J)
    (he : ∀ j, A.lab j = A.lab (e j)) (h : ∀ j, Iso T (f j) (g (e j))) :
    Iso T (A.join f) (A.join g) := by
  choose d hd using h
  let m := Equiv.sumCongr (Equiv.refl A.rest) (e.prodShear d)
  refine ⟨m, ?_⟩
  intro α _ P hp x
  let c : Bool → J → M := fun w j => if w then A.c (e j) else A.c j
  let t : α → Option J := A.block ∘ x
  let y : Bool → α → M := fun w => if w then A.join g ∘ m ∘ x else A.join f ∘ x
  have hc : ∀ w j, T.tag (c w j) = some (A.lab j) := by
    rintro (_|_) j
    · exact A.mark j
    · exact (A.mark (e j)).trans (congrArg some (he j).symm)
  have ht : ∀ w a j, T.E (y w a) (c w j) ↔ t a = some j := by
    rintro (_|_) a j
    · exact A.inside f hf (x a) j
    · refine (A.inside g hg (m (x a)) (e j)).trans ?_
      change A.block (m (x a)) = some (e j) ↔ A.block (x a) = some j
      rcases x a with b | ⟨k,n⟩
      · exact iff_of_false (fun h => nomatch h) (fun h => nomatch h)
      · change some (e k) = some (e j) ↔ some k = some j
        simp
  apply T.boxes A.lab c hc (fun p => p false ↔ p true)
    (fun _ _ hp hq => and_congr hp hq) (fun _ _ h => exists_congr h) P hp y t ht
  intro β _ Q hQ r j hr
  change Q (A.join f ∘ x ∘ r) ↔ Q (A.join g ∘ m ∘ x ∘ r)
  cases j with
  | none =>
    have h : A.join f ∘ x ∘ r = A.join g ∘ m ∘ x ∘ r := by
      funext a
      obtain ⟨b,hb⟩ := A.cases_rest (u := x (r a)) (hr a)
      simp only [Function.comp_apply, hb]
      rfl
    rw [h]
  | some j =>
    choose n hn using fun a => A.cases_block (u := x (r a)) (j := j) (hr a)
    rw [show x ∘ r = A.point j ∘ n from funext hn]
    exact hd j β Q hQ n

/-- Each isomorphism of the outputs restricts to honest bijections of classes. -/
theorem read_match (hf : ∀ j, ClassModel T (A.c j) (f j))
    (hg : ∀ j, ClassModel T (A.c j) (g j)) (h : Iso T (A.join f) (A.join g)) :
    ∃ e : J ≃ J, (∀ j, A.lab j = A.lab (e j)) ∧ ∀ j, Iso T (f j) (g (e j)) := by
  classical
  obtain ⟨m,hm⟩ := h
  have marks (u : A.Domain) : (A.block u).map A.lab = (A.block (m u)).map A.lab := by
    rw [← A.type_of hf u, ← A.type_of hg (m u)]
    exact T.complete fun Q hQ _ => hm Unit Q hQ (fun _ => u)
  have tagged (j : J) : ∃ k, A.block (m (A.point j 0)) = some k ∧ A.lab j = A.lab k := by
    have t := marks (A.point j 0)
    change some (A.lab j) = _ at t
    cases he : A.block (m (A.point j 0)) with
    | none => rw [he] at t; contradiction
    | some k => rw [he] at t; exact ⟨k,rfl,Option.some.inj t⟩
  choose p hp using tagged
  have equiv (u v : A.Domain) :
      T.E (A.join f u) (A.join f v) ↔ T.E (A.join g (m u)) (A.join g (m v)) :=
    hm Bool _ (T.defined false true) (fun b => if b then v else u)
  have perm (u : A.Domain) (j : J) : A.block u = some j ↔ A.block (m u) = some (p j) := by
    rw [← A.on_block hf u j, equiv, ← A.inside g hg]
    have he := (A.inside g hg _ _).mpr (hp j).1
    exact ⟨fun h => T.equiv.trans h he, fun h => T.equiv.trans h (T.equiv.symm he)⟩
  have bij : Function.Bijective p := by
    constructor
    · intro j k hj
      exact Option.some.inj <| (perm (A.point j 0) k).mpr
        ((hp j).1.trans (congrArg some hj))
    · intro k
      obtain ⟨u, hu⟩ := m.surjective (A.point k 0)
      cases he : A.block u with
      | none =>
        have t := marks u
        rw [hu, he] at t
        contradiction
      | some j =>
        have z := (perm u j).mp he
        rw [hu] at z
        exact ⟨j,Option.some.inj z.symm⟩
  refine ⟨Equiv.ofBijective p bij, fun j => (hp j).2, ?_⟩
  intro j
  choose d hd using fun n => A.cases_block ((perm (A.point j n) j).mp rfl)
  have dbij : Function.Bijective d := by
    constructor
    · intro n r e
      have t := m.injective ((hd n).trans ((congrArg (A.point (p j)) e).trans (hd r).symm))
      exact congrArg Prod.snd (Sum.inr.inj t)
    · intro n
      obtain ⟨u,hu⟩ := m.surjective (A.point (p j) n)
      obtain ⟨r,rfl⟩ := A.cases_block ((perm u j).mpr (by rw [hu]; rfl))
      exact ⟨r,congrArg Prod.snd (Sum.inr.inj ((hd r).symm.trans hu))⟩
  refine ⟨Equiv.ofBijective d dbij, ?_⟩
  intro α _ P hP x
  have a := hm α P hP (A.point j ∘ x)
  rw [show m ∘ A.point j ∘ x = A.point (p j) ∘ d ∘ x from funext fun i => hd (x i)] at a
  exact a

end Reference
end IU.Ch5

#print axioms IU.Ch5.Reference.lift_match
#print axioms IU.Ch5.Reference.read_match
