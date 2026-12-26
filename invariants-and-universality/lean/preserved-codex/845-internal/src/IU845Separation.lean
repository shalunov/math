import IU845Model
namespace IU845
open FirstOrder FirstOrder.Language
universe u
variable {M : Type u} [L.Structure M]
variable {α : Type} {x y : (α → M) → M} {P Q : (α → M) → Prop}

def D (p : (α → M) → Prop) := (Set.univ : Set M).Definable L {v | p v}
def Atom (t : (α → M) → M) := ∃ j : (Set.univ : Set M) ⊕ α,
  ∀ v, Sum.elim (fun c => c.val) v j = t v

omit [L.Structure M] in
theorem atomParam (c : M) : Atom (fun _ : α → M => c) :=
  ⟨.inl ⟨c, trivial⟩, fun _ => rfl⟩
omit [L.Structure M] in
theorem atomVar (j : α) : Atom (fun v : α → M => v j) := ⟨.inr j, fun _ => rfl⟩

def letter : L.Relations 2 := Sym.mem

theorem dMem (hx : Atom x) (hy : Atom y) : D fun v => x v ∈ₘ y v := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨Relations.formula₂ (L := L) letter (.var a) (.var b), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.realize_rel₂, Term.realize_var]
  rw [ha, hb]
  rfl

theorem dEq (hx : Atom x) (hy : Atom y) : D fun v => x v = y v := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨Term.equal (.var a) (.var b), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.realize_equal, Term.realize_var]
  rw [ha, hb]

theorem dAnd (hp : D P) (hq : D Q) : D fun v => P v ∧ Q v :=
  Set.Definable.inter hp hq
theorem dOr (hp : D P) (hq : D Q) : D fun v => P v ∨ Q v :=
  Set.Definable.union hp hq
theorem dNot (hp : D P) : D fun v => ¬ P v := Set.Definable.compl hp
theorem dImp (hp : D P) (hq : D Q) : D fun v => P v → Q v := by
  simp_rw [imp_iff_not_or]
  exact dOr (dNot hp) hq
theorem dIff (hp : D P) (hq : D Q) : D fun v => P v ↔ Q v := by
  simp_rw [iff_iff_implies_and_implies]
  exact dAnd (dImp hp hq) (dImp hq hp)

theorem dEx {R : (α → M) → M → Prop}
    (hp : D fun v : α ⊕ Fin 1 → M => R (v ∘ Sum.inl) (v (.inr 0))) :
    D fun v => ∃ b, R v b := by
  have hd := Set.Definable.image_comp_sumInl_fin 1 hp
  have h : {v | ∃ b, R v b} =
      (fun g : α ⊕ Fin 1 → M => g ∘ Sum.inl) ''
        {g | R (g ∘ Sum.inl) (g (.inr 0))} := by
    ext v
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨Sum.elim v (fun _ => b), hb, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨_, hg⟩
  unfold D
  rw [h]
  exact hd

theorem dAll {R : (α → M) → M → Prop}
    (hp : D fun v : α ⊕ Fin 1 → M => R (v ∘ Sum.inl) (v (.inr 0))) :
    D fun v => ∀ b, R v b := by
  have h := dNot (dEx (R := fun v b => ¬ R v b) (dNot hp))
  simpa only [not_exists, not_not] using h

omit [L.Structure M] in
theorem atomLift (h : Atom x) : Atom (fun v : α ⊕ Fin 1 → M => x (v ∘ Sum.inl)) := by
  obtain ⟨a,ha⟩ := h
  cases a with
  | inl a => exact ⟨.inl a, fun v => ha (v ∘ Sum.inl)⟩
  | inr a => exact ⟨.inr (.inl a), fun v => ha (v ∘ Sum.inl)⟩

macro "first_order" : tactic => `(tactic|
  repeat' first
    | assumption
    | apply dMem
    | apply dEq
    | apply dAnd
    | apply dOr
    | apply dNot
    | apply dImp
    | apply dIff
    | apply dEx
    | apply dAll
    | apply atomParam
    | apply atomVar
    | apply atomLift)

theorem dPair {p : (α → M) → M} (ha : Atom x) (hb : Atom y) (hp : Atom p) :
    D fun v => Pair (x v) (y v) (p v) := by
  unfold Pair
  first_order

theorem dOP {p : (α → M) → M} (ha : Atom x) (hb : Atom y) (hp : Atom p) :
    D fun v => OP (x v) (y v) (p v) := by
  unfold OP
  apply dEx
  apply dEx
  apply dAnd
  · exact dPair (atomLift (atomLift ha)) (atomLift (atomLift ha)) (atomVar _)
  apply dAnd
  · exact dPair (atomLift (atomLift ha)) (atomLift (atomLift hb)) (atomVar _)
  exact dPair (atomVar _) (atomVar _) (atomLift (atomLift hp))

theorem dAt {f : (α → M) → M} (hf : Atom f) (hx : Atom x) (hy : Atom y) :
    D fun v => At (f v) (x v) (y v) := by
  unfold At
  apply dEx
  exact dAnd (dMem (atomVar _) (atomLift hf)) (dOP (atomLift hx) (atomLift hy) (atomVar _))

end IU845
