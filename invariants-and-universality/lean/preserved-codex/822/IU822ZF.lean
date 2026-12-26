import IU822Base

/-!
Pure first-order ZF for the internal diagonal lemma. The schemes use arbitrary
finite tuples of universally quantified parameters in the membership language.
-/
noncomputable section
open FirstOrder FirstOrder.Language
universe u
namespace IU822Internal
namespace SyntaxZF
variable {α : Type} {M : Type u} [L.Structure M]

def atom (a b : α) : L.Formula α :=
  Relations.formula₂ (L := L) ⟨rfl⟩ (.var a) (.var b)
def same (a b : α) : L.Formula α :=
  Term.equal (L := L) (.var a) (.var b)
def every (φ : L.Formula (α ⊕ Unit)) : L.Formula α := φ.iAlls Unit
def someOne (φ : L.Formula (α ⊕ Unit)) : L.Formula α := φ.iExs Unit
def uniqueOne (φ : L.Formula (α ⊕ Unit)) : L.Formula α := φ.iExsUnique Unit
def close [Finite α] (φ : L.Formula α) : L.Sentence :=
  Formula.iAlls α (φ.relabel (Sum.inr : α → Empty ⊕ α))

theorem atom_iff (v : α → M) (a b : α) :
    (atom a b).Realize v ↔ mem (v a) (v b) := by
  rw [atom, Formula.realize_rel₂, Term.realize_var, Term.realize_var]
  unfold mem
  rw [iff_eq_eq]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · have : j = 0 := Subsingleton.elim _ _
    subst j
    rfl

theorem same_iff (v : α → M) (a b : α) :
    (same a b).Realize v ↔ v a = v b := by
  rw [same, Formula.realize_equal, Term.realize_var, Term.realize_var]

theorem every_iff (v : α → M) (φ : L.Formula (α ⊕ Unit)) :
    (every φ).Realize v ↔ ∀ x : M, φ.Realize (Sum.elim v (fun _ => x)) := by
  rw [every, Formula.realize_iAlls]
  exact ⟨fun h x => h (fun _ => x), fun h f => h (f ())⟩

theorem someOne_iff (v : α → M) (φ : L.Formula (α ⊕ Unit)) :
    (someOne φ).Realize v ↔ ∃ x : M, φ.Realize (Sum.elim v (fun _ => x)) := by
  rw [someOne, Formula.realize_iExs]
  exact ⟨fun ⟨f, h⟩ => ⟨f (), h⟩, fun ⟨x, h⟩ => ⟨fun _ => x, h⟩⟩

theorem uniqueOne_iff (v : α → M) (φ : L.Formula (α ⊕ Unit)) :
    (uniqueOne φ).Realize v ↔ ∃! x : M, φ.Realize (Sum.elim v (fun _ => x)) := by
  rw [uniqueOne, Formula.realize_iExsUnique]
  constructor
  · rintro ⟨f, h, u⟩
    exact ⟨f (), h, fun x hx => congrFun (u (fun _ => x) hx) ()⟩
  · rintro ⟨x, h, u⟩
    refine ⟨fun _ => x, h, fun f hf => ?_⟩
    funext i
    cases i
    exact u (f ()) hf

theorem close_iff [Finite α] (φ : L.Formula α) :
    M ⊨ close φ ↔ ∀ v : α → M, φ.Realize v := by
  simp only [close, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
    Sum.elim_comp_inr]

/- The newest variable is v0. Each quantified variable adds one right summand. -/
def v0 : α ⊕ Unit := .inr ()
def v1 : (α ⊕ Unit) ⊕ Unit := .inl v0
def v2 : ((α ⊕ Unit) ⊕ Unit) ⊕ Unit := .inl v1
def v3 : (((α ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit := .inl v2

def extensionalityAx : L.Sentence :=
  every <| every <| (every ((atom v0 v2).iff (atom v0 v1))).imp (same v1 v0)
def emptyAx : L.Sentence :=
  someOne <| every <| (atom v0 v1).not
def pairingAx : L.Sentence :=
  every <| every <| someOne <| every <|
    (atom v0 v1).iff (same v0 v3 ⊔ same v0 v2)
def unionAx : L.Sentence :=
  every <| someOne <| every <|
    (atom v0 v1).iff (someOne (atom v0 v3 ⊓ atom v1 v0))
def powerAx : L.Sentence :=
  every <| someOne <| every <|
    (atom v0 v1).iff (every ((atom v0 v1).imp (atom v0 v3)))
def infinityAx : L.Sentence :=
  someOne <|
    (someOne (atom v0 v1 ⊓ every (atom v0 v1).not)) ⊓
    (every ((atom v0 v1).imp
      (someOne (atom v0 v2 ⊓ every ((atom v0 v1).iff (atom v0 v2 ⊔ same v0 v2))))))
def foundationAx : L.Sentence :=
  every <| (someOne (atom v0 v1)).imp
    (someOne (atom v0 v1 ⊓ every ((atom v0 v1).imp (atom v0 v2).not)))

variable {n : ℕ}
def separationAx (φ : L.Formula (Fin n ⊕ Fin 1)) : L.Sentence :=
  close (α := Fin n) <| every <| someOne <| every <|
    (atom v0 v1).iff (atom v0 v2 ⊓
      φ.relabel (Sum.elim (fun i => .inl (.inl (.inl i))) (fun _ => v0)))

def replacementAx (φ : L.Formula (Fin n ⊕ Fin 2)) : L.Sentence :=
  close (α := Fin n) <| every <|
    (every ((atom v0 v1).imp (uniqueOne
      (φ.relabel (Sum.elim (fun i => .inl (.inl (.inl i))) ![v1, v0]))))).imp
    (someOne <| every <| (atom v0 v1).iff <|
      someOne (atom v0 v3 ⊓
        φ.relabel (Sum.elim (fun i => .inl (.inl (.inl (.inl i)))) ![v0, v1])))

inductive IsAxiom : L.Sentence → Prop
  | extensionality : IsAxiom extensionalityAx
  | empty : IsAxiom emptyAx
  | pairing : IsAxiom pairingAx
  | union : IsAxiom unionAx
  | power : IsAxiom powerAx
  | infinity : IsAxiom infinityAx
  | foundation : IsAxiom foundationAx
  | separation {k : ℕ} (φ : L.Formula (Fin k ⊕ Fin 1)) : IsAxiom (separationAx φ)
  | replacement {k : ℕ} (φ : L.Formula (Fin k ⊕ Fin 2)) : IsAxiom (replacementAx φ)

end SyntaxZF
open SyntaxZF
def zf : L.Theory := {σ | IsAxiom σ}

variable {M : Type u} [L.Structure M]

theorem zf_extensionality (h : M ⊨ zf) (a b : M) (he : ∀ x, mem x a ↔ mem x b) :
    a = b := by
  have hh := h.realize_of_mem extensionalityAx IsAxiom.extensionality
  simp only [extensionalityAx, Sentence.Realize, every_iff, Formula.realize_imp, Formula.realize_iff, atom_iff, same_iff, v2, v1, v0,
    Sum.elim_inl, Sum.elim_inr] at hh
  exact hh a b he

theorem zf_empty (h : M ⊨ zf) :
    ∃ e : M, ∀ x, ¬mem x e := by
  have hh := h.realize_of_mem emptyAx IsAxiom.empty
  simp only [emptyAx, Sentence.Realize, every_iff, someOne_iff, Formula.realize_not, atom_iff, v1, v0,
    Sum.elim_inl, Sum.elim_inr] at hh
  exact hh

theorem zf_pairing (h : M ⊨ zf) (a b : M) :
    ∃ p : M, ∀ x, mem x p ↔ x = a ∨ x = b := by
  have hh := h.realize_of_mem pairingAx IsAxiom.pairing
  simp only [pairingAx, Sentence.Realize, every_iff, someOne_iff, Formula.realize_iff, Formula.realize_sup, atom_iff, same_iff, v3, v2, v1, v0,
    Sum.elim_inl, Sum.elim_inr] at hh
  exact hh a b

theorem zf_union (h : M ⊨ zf) (a : M) :
    ∃ b : M, ∀ x, mem x b ↔ ∃ y, mem y a ∧ mem x y := by
  have hh := h.realize_of_mem unionAx IsAxiom.union
  simp only [unionAx, Sentence.Realize, every_iff, someOne_iff, Formula.realize_iff, Formula.realize_inf, atom_iff, v3, v1, v0,
    Sum.elim_inl, Sum.elim_inr] at hh
  exact hh a

theorem zf_power (h : M ⊨ zf) (a : M) :
    ∃ b : M, ∀ x, mem x b ↔ ∀ y, mem y x → mem y a := by
  have hh := h.realize_of_mem powerAx IsAxiom.power
  simp only [powerAx, Sentence.Realize, every_iff, someOne_iff, Formula.realize_iff, Formula.realize_imp, atom_iff, v3, v1, v0,
    Sum.elim_inl, Sum.elim_inr] at hh
  exact hh a

theorem zf_infinity (h : M ⊨ zf) :
    ∃ a : M, (∃ e, mem e a ∧ ∀ x, ¬mem x e) ∧
      ∀ x, mem x a → ∃ y, mem y a ∧ ∀ z, mem z y ↔ mem z x ∨ z = x := by
  have hh := h.realize_of_mem infinityAx IsAxiom.infinity
  simp only [infinityAx, Sentence.Realize, every_iff, someOne_iff, Formula.realize_iff, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup, Formula.realize_not, same_iff, atom_iff, v2, v1, v0,
    Sum.elim_inl, Sum.elim_inr] at hh
  exact hh

theorem zf_foundation (h : M ⊨ zf) (a : M) (ha : ∃ x, mem x a) :
    ∃ x, mem x a ∧ ∀ y, mem y x → ¬mem y a := by
  have hh := h.realize_of_mem foundationAx IsAxiom.foundation
  simp only [foundationAx, Sentence.Realize, every_iff, someOne_iff, Formula.realize_imp, Formula.realize_inf, Formula.realize_not, atom_iff, v2, v1, v0,
    Sum.elim_inl, Sum.elim_inr] at hh
  exact hh a ha

/-- Reduce a formula with arbitrary parameters to the finite parameter tuple
required by a scheme instance. This reduction works in any model universe. -/
theorem zf_finite_params {k : ℕ} {P : Set (Fin k → M)}
    (hp : (Set.univ : Set M).Definable L P) :
    ∃ n : ℕ, ∃ φ : L.Formula (Fin n ⊕ Fin k), ∃ v : Fin n → M,
      ∀ x : Fin k → M, x ∈ P ↔ φ.Realize (Sum.elim v x) := by
  obtain ⟨A, _, ha⟩ := Set.definable_iff_finitely_definable.mp hp
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp ha
  let e := Fintype.equivFin (↑A)
  refine ⟨_, φ.relabel (Sum.map e id), fun i => ↑(e.symm i), fun x => ?_⟩
  rw [hφ, Set.mem_ofPred, Formula.realize_relabel, iff_eq_eq]
  apply congrArg (fun w => φ.Realize w)
  funext i
  cases i with
  | inl a => simp only [Function.comp_apply, Sum.map_inl, Sum.elim_inl, Equiv.symm_apply_apply]
  | inr b => rfl

theorem zf_separation_formula (h : M ⊨ zf) {n : ℕ}
    (φ : L.Formula (Fin n ⊕ Fin 1)) (v : Fin n → M) (a : M) :
    ∃ b : M, ∀ x, mem x b ↔ mem x a ∧ φ.Realize (Sum.elim v (fun _ => x)) := by
  have hh := h.realize_of_mem (separationAx φ) (IsAxiom.separation φ)
  rw [separationAx, close_iff] at hh
  have ha := (every_iff _ _).mp (hh v) a
  obtain ⟨b, hb⟩ := (someOne_iff _ _).mp ha
  refine ⟨b, fun x => ?_⟩
  have hx := (every_iff _ _).mp hb x
  rw [Formula.realize_iff, Formula.realize_inf, atom_iff, atom_iff,
    Formula.realize_relabel] at hx
  refine hx.trans (and_congr Iff.rfl ?_)
  rw [iff_eq_eq]
  apply congrArg (fun w => φ.Realize w)
  funext i
  cases i <;> rfl

theorem zf_separation (h : M ⊨ zf) (a : M) {P : Set M}
    (hp : (Set.univ : Set M).Definable₁ L P) :
    ∃ b : M, ∀ x, mem x b ↔ mem x a ∧ x ∈ P := by
  obtain ⟨n, φ, v, hv⟩ := zf_finite_params hp
  obtain ⟨b, hb⟩ := zf_separation_formula h φ v a
  exact ⟨b, fun x => (hb x).trans (and_congr Iff.rfl (hv (fun _ => x)).symm)⟩

theorem zf_replacement_formula (h : M ⊨ zf) {n : ℕ}
    (φ : L.Formula (Fin n ⊕ Fin 2)) (v : Fin n → M) (a : M)
    (hf : ∀ x, mem x a → ∃! y, φ.Realize (Sum.elim v ![x, y])) :
    ∃ b : M, ∀ y, mem y b ↔ ∃ x, mem x a ∧ φ.Realize (Sum.elim v ![x, y]) := by
  have hh := h.realize_of_mem (replacementAx φ) (IsAxiom.replacement φ)
  rw [replacementAx, close_iff] at hh
  have ha := (every_iff _ _).mp (hh v) a
  rw [Formula.realize_imp] at ha
  have hi : ∀ x : M, mem x a →
      ∃! y, φ.Realize ((Sum.elim (Sum.elim (Sum.elim v (fun _ : Unit => a))
        (fun _ : Unit => x)) (fun _ : Unit => y)) ∘
        Sum.elim (fun i => .inl (.inl (.inl i))) ![v1, v0]) := by
    intro x hx
    have he : ∀ y : M, (Sum.elim (Sum.elim (Sum.elim v (fun _ : Unit => a))
        (fun _ : Unit => x)) (fun _ : Unit => y)) ∘
        Sum.elim (fun i => .inl (.inl (.inl i))) ![v1, v0] = Sum.elim v ![x, y] := by
      intro y
      funext i
      cases i with
      | inl j => rfl
      | inr j =>
        refine Fin.cases ?_ (fun k => ?_) j
        · rfl
        · have hk : k = 0 := Subsingleton.elim _ _
          subst k
          rfl
    simp only [he]
    exact hf x hx
  simp only [every_iff, Formula.realize_imp, uniqueOne_iff, Formula.realize_relabel,
    atom_iff, someOne_iff, Formula.realize_iff, Formula.realize_inf] at ha
  obtain ⟨b, hb⟩ := ha hi
  refine ⟨b, fun y => (hb y).trans ?_⟩
  refine exists_congr (fun x => and_congr Iff.rfl ?_)
  rw [iff_eq_eq]
  apply congrArg (fun w => φ.Realize w)
  funext i
  cases i with
  | inl j => rfl
  | inr j =>
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · have hk : k = 0 := Subsingleton.elim _ _
      subst k
      rfl

theorem zf_replacement (h : M ⊨ zf) (a : M) {P : Set (M × M)}
    (hp : (Set.univ : Set M).Definable₂ L P)
    (hf : ∀ x, mem x a → ∃! y, (x, y) ∈ P) :
    ∃ b : M, ∀ y, mem y b ↔ ∃ x, mem x a ∧ (x, y) ∈ P := by
  obtain ⟨n, φ, v, hv⟩ := zf_finite_params hp
  have he (x y : M) : (x,y) ∈ P ↔ φ.Realize (Sum.elim v ![x,y]) := hv ![x,y]
  have hfun : ∀ x, mem x a → ∃! y, φ.Realize (Sum.elim v ![x, y]) := by
    simp only [← he]
    exact hf
  obtain ⟨b, hb⟩ := zf_replacement_formula h φ v a hfun
  exact ⟨b, fun y => (hb y).trans (exists_congr (fun x => and_congr Iff.rfl (he x y).symm))⟩

/- The natural numbers of the structure. -/

theorem zf_zero_unique (h : M ⊨ zf) {x y : M} (hx : zero x) (hy : zero y) : x = y :=
  zf_extensionality h x y (fun z => ⟨fun hzx => (hx z hzx).elim, fun hzy => (hy z hzy).elim⟩)

theorem zf_succ_unique (h : M ⊨ zf) {x y z : M} (hy : succ x y) (hz : succ x z) : y = z :=
  zf_extensionality h y z (fun t => (hy t).trans (hz t).symm)

theorem zf_succ (h : M ⊨ zf) (x : M) : ∃ y, succ x y := by
  obtain ⟨s, hs⟩ := zf_pairing h x x
  obtain ⟨p, hp⟩ := zf_pairing h x s
  obtain ⟨y, hy⟩ := zf_union h p
  refine ⟨y, fun z => (hy z).trans ?_⟩
  constructor
  · rintro ⟨b, hb, hz⟩
    rcases (hp b).mp hb with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr (((hs z).mp hz).elim id id)
  · rintro (hz | hz)
    · exact ⟨x, (hp _).mpr (Or.inl rfl), hz⟩
    · exact ⟨s, (hp _).mpr (Or.inr rfl), (hs z).mpr (Or.inl hz)⟩

theorem zf_isTwo (h : M ⊨ zf) : ∃ t : M, isTwo t := by
  obtain ⟨z, hz⟩ := zf_empty h
  obtain ⟨o, ho⟩ := zf_succ h z
  obtain ⟨t, ht⟩ := zf_pairing h z o
  refine ⟨t, fun x => (ht x).trans ?_⟩
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl hz
    · exact Or.inr ⟨z, hz, ho⟩
  · rintro (he | ⟨e, he, hs⟩)
    · exact Or.inl (zf_zero_unique h he hz)
    · have hez := zf_zero_unique h he hz
      subst e
      exact Or.inr (zf_succ_unique h hs ho)

theorem inductiveSet.mem_zero (h : M ⊨ zf) {a z : M} (ha : inductiveSet a)
    (hz : zero z) : mem z a := by
  obtain ⟨e, he, hea⟩ := ha.1
  exact zf_zero_unique h he hz ▸ hea

theorem inductiveSet.mem_succ (h : M ⊨ zf) {a x y : M} (ha : inductiveSet a)
    (hx : mem x a) (hs : succ x y) : mem y a := by
  obtain ⟨e, he, hea⟩ := ha.2 x hx
  exact zf_succ_unique h he hs ▸ hea

namespace SyntaxZF

def inductiveFormula {α : Type} (b : α) : L.Formula α :=
  (someOne (every (atom v0 v1).not ⊓ atom v0 (.inl b))) ⊓
  (every ((atom v0 (.inl b)).imp
    (someOne (every ((atom v0 v1).iff (atom v0 v2 ⊔ same v0 v2)) ⊓ atom v0 (.inl (.inl b))))))

theorem realize_inductiveFormula {α : Type} (b : α) (v : α → M) :
    (inductiveFormula b).Realize v ↔ inductiveSet (v b) := by
  simp only [inductiveFormula, inductiveSet, zero, succ, every_iff, someOne_iff,
    Formula.realize_not, Formula.realize_inf, Formula.realize_iff, Formula.realize_sup,
    Formula.realize_imp, same_iff, atom_iff, v2, v1, v0, Sum.elim_inl, Sum.elim_inr]

theorem definable_omega_kernel : (Set.univ : Set M).Definable₁ L
    {x | ∀ a, inductiveSet a → mem x a} := by
  unfold Set.Definable₁
  apply Set.Definable.mono _ (Set.empty_subset _)
  apply Set.empty_definable_iff.mpr
  refine ⟨every ((inductiveFormula v0).imp (atom (.inl 0) v0)), Set.ext fun x => ?_⟩
  simp only [Set.mem_ofPred, every_iff, Formula.realize_imp,
    realize_inductiveFormula, atom_iff, v0, Sum.elim_inl, Sum.elim_inr]

end SyntaxZF

theorem zf_omega (h : M ⊨ zf) : ∃ w : M, omega w := by
  obtain ⟨a, ⟨z, hza, hz⟩, ha⟩ := zf_infinity h
  have hi : inductiveSet a := by
    refine ⟨⟨z, hz, hza⟩, fun x hx => ?_⟩
    obtain ⟨y, hy, hs⟩ := ha x hx
    exact ⟨y, hs, hy⟩
  obtain ⟨w, hw⟩ := zf_separation h a definable_omega_kernel
  refine ⟨w, ⟨⟨z, hz, (hw z).mpr ⟨hza, fun _ hb => hb.mem_zero h hz⟩⟩, ?_⟩,
    fun b hb x hx => ((hw x).mp hx).2 b hb⟩
  intro x hx
  obtain ⟨hxa, hall⟩ := (hw x).mp hx
  obtain ⟨y, hy, hya⟩ := hi.2 x hxa
  exact ⟨y, hy, (hw y).mpr ⟨hya, fun b hb => hb.mem_succ h (hall b hb) hy⟩⟩

theorem omega.mem_iff {w : M} (hw : omega w) (x : M) : mem x w ↔ nat x := by
  refine ⟨fun hx => ⟨w, hw, hx⟩, ?_⟩
  rintro ⟨a, ha, hx⟩
  exact ha.2 w hw.1 x hx

theorem zf_omega_unique (h : M ⊨ zf) {v w : M} (hv : omega v) (hw : omega w) : v = w :=
  zf_extensionality h v w (fun x => (hv.mem_iff x).trans (hw.mem_iff x).symm)

theorem zf_induction (h : M ⊨ zf) {P : Set M}
    (hp : (Set.univ : Set M).Definable₁ L P) (hz : ∀ e, zero e → e ∈ P)
    (hs : ∀ x y, nat x → x ∈ P → succ x y → y ∈ P) : ∀ x, nat x → x ∈ P := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨b, hb⟩ := zf_separation h w hp
  obtain ⟨e, he, hew⟩ := hw.1.1
  have hi : inductiveSet b := by
    refine ⟨⟨e, he, (hb e).mpr ⟨hew, hz e he⟩⟩, fun x hx => ?_⟩
    obtain ⟨hxw, hxp⟩ := (hb x).mp hx
    obtain ⟨y, hy, hyw⟩ := hw.1.2 x hxw
    exact ⟨y, hy, (hb y).mpr ⟨hyw, hs x y ⟨w, hw, hxw⟩ hxp hy⟩⟩
  exact fun x hx => ((hb x).mp (hw.2 b hi x ((hw.mem_iff x).mpr hx))).2

end IU822Internal
