import Reference
import Split
import Mathlib.Basic.Finite.Sum

/-! The elementary substructure test for `ind:thm:class`,
Independent-Classes.tex, lines 76–90. -/

namespace IU.Ch5

variable {M I J α : Type} {T : Theory M I} [Finite α]

/-- Nullary Boolean conditions on a tuple with a witness slot. -/
private theorem constant_mem (T : Theory M I) (α : Type) [Finite α] (p : Prop) :
    (fun _ => p) ∈ T.D (Option α) := by
  by_cases h : p
  · simpa [h] using T.eq (none : Option α) none
  · simpa [h] using T.neg (T.eq (none : Option α) none)

/-- Finite conjunction of definable conditions. -/
private theorem all_mem {β : Type} [Finite β] (Q : β → (Option α → M) → Prop)
    (h : ∀ b, Q b ∈ T.D (Option α)) :
    (fun x => ∀ b, Q b x) ∈ T.D (Option α) := by
  classical
  let := Fintype.ofFinite β
  have aux (s : Finset β) : (fun x => ∀ b ∈ s, Q b x) ∈ T.D (Option α) := by
    induction s using Finset.induction_on with
    | empty => simpa using constant_mem T α True
    | insert b s _ ih => simpa using T.conj (h b) ih
  simpa using aux Finset.univ

namespace Reference

variable (A : Reference T J) (f : J → ℕ → M) (hf : ∀ j, ClassModel T (A.c j) (f j))

include hf in
/-- A witness in a designated class can be moved to its elementary copy.
The other parameters retain the right-hand side of a true rectangle. -/
private theorem move_witness (P : (Option α → M) → Prop) (hp : P ∈ T.D (Option α))
    (u : α → A.Domain) (y : M) (hy : P (plug y (A.join f ∘ u)))
    (j : J) (hj : T.E y (A.c j)) :
    ∃ z ∈ Set.range (A.join f), P (plug z (A.join f ∘ u)) := by
  classical
  let x := A.join f ∘ u
  let s : Set (Option α) := {a | T.E (plug y x a) (A.c j)}
  have same (z : M) (hz : T.E z (A.c j)) (a : Option α) : T.E (plug z x a) (A.c j) ↔ a ∈ s := by
    cases a with
    | none => exact iff_of_true hz hj
    | some a => rfl
  obtain ⟨n,L,R,hl,_,split⟩ := T.split hp s (A.lab j)
  have sep (z : M) (hz : T.E z (A.c j)) :=
    split (plug z x) (A.c j) (A.mark j) (same z hz)
  obtain ⟨k,hk,hr⟩ := (sep y hj).mp hy
  -- Only the coordinates of the block matter on the left.
  have idx (a : α) : ∃ m, some a ∈ s → x a = f j m := by
    by_cases ha : some a ∈ s
    · have e := (A.inside f hf (u a) j).mp ha
      change ∃ m, some a ∈ s → A.join f (u a) = f j m
      generalize u a = v at e ⊢
      rcases v with b | ⟨l,m⟩
      · cases e
      · cases Option.some.inj e
        exact ⟨m,fun _ => rfl⟩
    · exact ⟨0,fun h => False.elim (ha h)⟩
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice idx
  have left (z : M) :
      (fun a : s => plug z x a.val) = plug z (f j ∘ v) ∘ Subtype.val := by
    funext a
    rcases a with ⟨_ | a,ha⟩
    · rfl
    · exact hv a ha
  have ldef := T.pull (hl k) (Subtype.val : s → Option α)
  rw [left] at hk
  obtain ⟨m,hm⟩ := (hf j).2.2 α _ ldef v ⟨y,hj,hk⟩
  refine ⟨f j m,⟨Sum.inr (j,m),rfl⟩,(sep _ ((hf j).2.1 m)).mpr ⟨k,?_,?_⟩⟩
  · rw [left]
    exact hm
  · have right : (fun a : ↥(sᶜ) => plug (f j m) x a.val) = fun a => plug y x a.val := by
      funext a
      rcases a with ⟨_ | a,ha⟩
      · exact False.elim (ha hj)
      · rfl
    rw [right]
    exact hr

/-- The old parameters used for avoidance are representatives, one for
each occupied class. All remainder elements stay fixed. -/
private def old : A.Domain → M := Sum.elim (fun b => b.val) (fun p => A.c p.1)

private theorem old_mem (u : A.Domain) : A.old u ∈ A.B := by
  rcases u with b | ⟨j,n⟩
  · exact b.property.1
  · exact A.mem j

private theorem old_rest (u : A.Domain) (h : A.block u = none) : A.join f u = A.old u := by
  rcases u with b | ⟨j,n⟩
  · rfl
  · cases h

include hf in
/-- With the occupied classes excluded, separation leaves a single
definable condition on the witness and old parameters. Elementarity in
the reference model then supplies a witness avoiding those classes. -/
private theorem outside_witness (P : (Option α → M) → Prop) (hp : P ∈ T.D (Option α))
    (u : α → A.Domain) (y : M) (hy : P (plug y (A.join f ∘ u)))
    (fresh : ∀ j, ¬ T.E y (A.c j)) :
    ∃ b ∈ A.B, P (plug b (A.join f ∘ u)) := by
  classical
  let x := A.join f ∘ u
  let t := plug none (A.block ∘ u)
  let K := {j : J // some j ∈ Set.range t}
  have hfin : (some ⁻¹' Set.range t).Finite :=
    (Set.finite_range t).preimage (Option.some_injective J).injOn
  let : Finite K := hfin.to_subtype
  let tag (a : Option α) : Option K := match h : t a with
    | none => none
    | some j => some ⟨j,a,h⟩
  have tag_eq (a : Option α) : (tag a).map Subtype.val = t a := by
    unfold tag
    split <;> simp_all only [Option.map_none, Option.map_some]
  have tag_iff (a : Option α) (j : K) : tag a = some j ↔ t a = some j.val := by
    rw [← tag_eq a]
    cases tag a <;> simp
    exact ⟨fun h => congrArg Subtype.val h, Subtype.ext⟩
  let Ω := {z : M // ∀ j : K, ¬ T.E z (A.c j.val)}
  let y₀ : Ω := ⟨y,fun j => fresh j.val⟩
  let fixed : α ⊕ K → M := Sum.elim (A.old ∘ u) (A.c ∘ Subtype.val)
  let Good (p : Ω → Prop) := ∃ Q ∈ T.D (Option (α ⊕ K)),
    ∀ ω : Ω, p ω ↔ Q (plug ω.val fixed)
  have hand : ∀ p q, Good p → Good q → Good (fun ω => p ω ∧ q ω) := by
    rintro p q ⟨L,hL,l⟩ ⟨R,hR,r⟩
    exact ⟨_,T.conj hL hR,fun ω => and_congr (l ω) (r ω)⟩
  have hor : ∀ (n : ℕ) (p : Fin n → Ω → Prop), (∀ k, Good (p k)) →
      Good (fun ω => ∃ k, p k ω) := by
    intro n p h
    choose Q hQ hω using h
    refine ⟨_,T.neg (all_mem _ (fun k => T.neg (hQ k))),fun ω => ?_⟩
    simp only [not_forall, not_not]
    exact exists_congr fun k => hω k ω
  have ht (ω : Ω) (a : Option α) (j : K) :
      T.E (plug ω.val x a) (A.c j.val) ↔ tag a = some j := by
    rw [tag_iff]
    cases a with
    | none => exact iff_of_false (ω.property j) (by simp [t])
    | some a => exact A.inside f hf (u a) j.val
  have reduce : Good (fun ω => P (plug ω.val x)) := by
    refine T.boxes (A.lab ∘ Subtype.val) (fun _ j => A.c j.val)
      (fun _ j => A.mark j.val) Good hand hor P hp (fun ω => plug ω.val x) tag ht ?_
    intro β _ Q hQ g j hg
    cases j with
    | none =>
      refine ⟨_,T.pull hQ (Option.map Sum.inl ∘ g),fun ω => ?_⟩
      apply iff_of_eq
      apply congrArg Q
      funext b
      have h : t (g b) = none := (tag_eq _).symm.trans (congrArg (Option.map Subtype.val) (hg b))
      simp only [Function.comp_apply]
      cases h' : g b with
      | none => rfl
      | some a =>
        rw [h'] at h
        exact A.old_rest f (u a) h
    | some j =>
      refine ⟨_,constant_mem T (α ⊕ K) (Q (plug y x ∘ g)),fun ω => ?_⟩
      apply iff_of_eq
      apply congrArg Q
      funext b
      have h := (tag_iff _ j).mp (hg b)
      simp only [Function.comp_apply]
      cases h' : g b with
      | none => rw [h'] at h; cases h
      | some a => rfl
  obtain ⟨Q,hQ,hω⟩ := reduce
  have avoid := all_mem _ (fun j : K =>
    T.neg (T.defined (none : Option (α ⊕ K)) (some (.inr j))))
  have fixed_mem (b : α ⊕ K) : fixed b ∈ A.B := by
    cases b with
    | inl a => exact A.old_mem (u a)
    | inr j => exact A.mem j.val
  obtain ⟨b,hb,hbQ,havoid⟩ := A.elem _ _ (T.conj hQ avoid) fixed fixed_mem
    ⟨y,(hω y₀).mp hy,y₀.property⟩
  exact ⟨b,hb,(hω ⟨b,havoid⟩).mpr hbQ⟩

include hf in
/-- The Tarski–Vaught test for the union of the fixed remainder and
all the chosen elementary copies. -/
theorem elementary_join : Elementary T (Set.range (A.join f)) := by
  intro α _ P hp x hx h
  obtain ⟨y,hy⟩ := h
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice hx
  have ex : x = A.join f ∘ u := (funext hu).symm
  subst x
  by_cases hit : ∃ j, T.E y (A.c j)
  · obtain ⟨j,hj⟩ := hit
    exact A.move_witness f hf P hp u y hy j hj
  obtain ⟨b,hb,hbP⟩ := A.outside_witness f hf P hp u y hy (not_exists.mp hit)
  by_cases htag : T.tag b = none
  · exact ⟨b,⟨.inl ⟨b,hb,htag⟩,rfl⟩,hbP⟩
  obtain ⟨j,hj⟩ := A.cover b hb htag
  exact A.move_witness f hf P hp u b hbP j hj

end Reference
end IU.Ch5

#print axioms IU.Ch5.Reference.elementary_join
