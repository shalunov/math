import IUGregoryCountableElementaryHulls

open Set Function
open scoped Classical
universe u v

namespace InvariantsUniversality.GregoryFragment

/-- A coherent system of actual induced models on underlying sets. Compatibility
of atoms is stated separately so the relation tape on the union is a real
definition, including relation symbols outside the selected fragment. -/
structure DirectedFragmentTower (I : Type v) (D : Type u) [Preorder I]
    (P : SubformulaFragment) where
  domains : I → Set D
  mono : Monotone domains
  tape : ∀ i, RelationTape (domains i)
  atoms : ∀ i j (h : i ≤ j) k l (t : Fin k → domains i),
    tape i k l t ↔ tape j k l (fun a => ⟨(t a).val, mono h (t a).property⟩)
  elem : ∀ i j (h : i ≤ j) n (p : Formula n), p ∈ P.formulas n →
    ∀ t : Fin n → domains i, p.realize (tape i) t ↔
      p.realize (tape j) (fun a => ⟨(t a).val, mono h (t a).property⟩)

namespace DirectedFragmentTower

variable {I : Type v} {D : Type u} [Preorder I] {P : SubformulaFragment}

def carrier (T : DirectedFragmentTower I D P) : Set D := ⋃ i,T.domains i

def into (T : DirectedFragmentTower I D P) (i : I) (d : T.domains i) : T.carrier :=
  ⟨d.val,mem_iUnion.mpr ⟨i,d.property⟩⟩

def lift (T : DirectedFragmentTower I D P) {i j : I} (h : i ≤ j)
    (d : T.domains i) : T.domains j := ⟨d.val,T.mono h d.property⟩

def unionTape (T : DirectedFragmentTower I D P) : RelationTape T.carrier :=
  fun k l t => ∃ (i : I) (s : Fin k → T.domains i), T.into i ∘ s = t ∧ T.tape i k l s

theorem lift_injective (T : DirectedFragmentTower I D P) {i j : I} (h : i ≤ j) :
    Injective (T.lift h) :=
  fun _ _ e => Subtype.ext (congrArg (fun x : T.domains j => x.val) e)

theorem into_injective (T : DirectedFragmentTower I D P) (i : I) :
    Injective (T.into i) :=
  fun _ _ e => Subtype.ext (congrArg (fun x : T.carrier => x.val) e)

private theorem snoc_comp {A : Type u} {B : Type v}
    (f : A → B) {n : ℕ} (t : Fin n → A) (a : A) :
    f ∘ Fin.snoc t a = Fin.snoc (f ∘ t) (f a) := by
  funext q
  refine Fin.lastCases ?_ (fun j => ?_) q <;> simp [Function.comp_apply]

theorem unionTape_agrees (T : DirectedFragmentTower I D P)
    (hdir : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k)
    (i : I) (k l : ℕ) (t : Fin k → T.domains i) :
    T.tape i k l t ↔ T.unionTape k l (T.into i ∘ t) := by
  constructor
  · intro ht
    exact ⟨i,t,rfl,ht⟩
  · rintro ⟨j,s,e,hs⟩
    obtain ⟨q,hiq,hjq⟩ := hdir i j
    have eqT : T.lift hjq ∘ s = T.lift hiq ∘ t := by
      funext a
      exact Subtype.ext (congrArg (fun x : T.carrier => x.val) (congrFun e a))
    apply (T.atoms i q hiq k l t).mpr
    change T.tape q k l (T.lift hiq ∘ t)
    exact eqT ▸ (T.atoms j q hjq k l s).mp hs

/-- Tarski's elementary-union lemma for the very same actual countable
infinitary formulas, over any binary-directed indexing order. -/
theorem realize_union (T : DirectedFragmentTower I D P)
    (hdir : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k)
    {n : ℕ} (p : Formula n) (hp : p ∈ P.formulas n)
    (i : I) (t : Fin n → T.domains i) :
    p.realize (T.tape i) t ↔ p.realize T.unionTape (T.into i ∘ t) := by
  induction p generalizing i with
  | equal a b =>
    exact ⟨congrArg (T.into i),fun e => T.into_injective i e⟩
  | relation l args =>
    exact T.unionTape_agrees hdir i _ l (t ∘ args)
  | neg p ih =>
    exact not_congr (ih (P.of_neg hp) i t)
  | conjunction ps ih =>
    exact forall_congr' (fun j => ih j (P.of_conjunction hp j) i t)
  | existsOne p ih =>
    have hp' := P.of_exists hp
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨T.into i a,snoc_comp (T.into i) t a ▸ (ih hp' i _).mp ha⟩
    · rintro ⟨a,ha⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp a.property
      obtain ⟨q,hiq,hjq⟩ := hdir i j
      let b : T.domains q := ⟨a.val,T.mono hjq hj⟩
      let s : Fin _ → T.domains q := T.lift hiq ∘ t
      have e : T.into q ∘ Fin.snoc s b = Fin.snoc (T.into i ∘ t) a := by
        rw [snoc_comp]
        rfl
      have hq : p.realize (T.tape q) (Fin.snoc s b) := (ih hp' q _).mpr (e.symm ▸ ha)
      exact (T.elem i q hiq _ (.existsOne p) hp t).mpr ⟨b,hq⟩

end DirectedFragmentTower
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DirectedFragmentTower.unionTape_agrees
#print axioms InvariantsUniversality.GregoryFragment.DirectedFragmentTower.realize_union
