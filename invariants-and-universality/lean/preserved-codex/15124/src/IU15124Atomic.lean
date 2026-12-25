import IU15124Clopens
import IUPrinted15121ActualAtomlessPowerTheoryBothElementaryHostNumbers
/-! §15.12.4. Finite OP and IP for genuine formulas, all stock models and
arbitrary finite tuple lengths. Positive sizes are cofinal. -/

open FirstOrder
namespace InvariantsUniversality.ResidualDetector.AtomicTest
universe u v
noncomputable section
section Semantics
variable {L : Language.{v,0}} {V W : Type} {M : Type u} [L.Structure M]

def ArrayAt (φ : L.Formula (V ⊕ W)) {n : ℕ}
    (x : Set (Fin n) → V → M) (y : Fin n → W → M) : Prop :=
  ∀ S j, φ.Realize (Sum.elim (x S) (y j)) ↔ j ∉ S

def FormulaIP (T : L.Theory) (φ : L.Formula (V ⊕ W)) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (D : Type u) (_ : L.Structure D), D ⊨ T ∧
    ∃ (x : Set (Fin n) → V → D) (y : Fin n → W → D), ArrayAt φ x y

def IP (T : L.Theory) : Prop :=
  ∃ (X Y : Type) (_ : Finite X) (_ : Finite Y) (φ : L.Formula (X ⊕ Y)), FormulaIP.{u,v} T φ

def NIP (T : L.Theory) : Prop := ¬ IP.{u,v} T

/-- The no-order-property definition, with a uniform finite bound per formula. -/
def Stable (T : L.Theory) : Prop :=
  ∀ (X Y : Type) [Finite X] [Finite Y] (φ : L.Formula (X ⊕ Y)),
    ∃ n : ℕ, 0 < n ∧ ∀ (D : Type u) [L.Structure D], D ⊨ T →
      ∀ (x : Fin n → X → D) (y : Fin n → Y → D),
      (∀ i j, φ.Realize (Sum.elim (x i) (y j)) ↔ i < j) → False

theorem stable_nip {T : L.Theory} (h : Stable.{u,v} T) : NIP.{u,v} T := by
  rintro ⟨X,Y,hX,hY,φ,hφ⟩
  obtain ⟨n,hn,hb⟩ := h X Y φ
  obtain ⟨D,s,hD,x,y,hr⟩ := hφ n hn
  exact hb D hD (fun i => x {j | ¬ i < j}) y fun i j =>
    (hr _ j).trans not_not

theorem ArrayAt.map {N : Type u} [L.Structure N] {φ : L.Formula (V ⊕ W)}
    (hφ : φ.IsAtomic) (e : L.Embedding M N) {n : ℕ}
    {x : Set (Fin n) → V → M} {y : Fin n → W → M} (h : ArrayAt φ x y) :
    ArrayAt φ (fun S => e ∘ x S) (fun j => e ∘ y j) := by
  intro S j
  have hh := (Language.BoundedFormula.IsQF.of_isAtomic hφ).realize_embedding
    e (v := Sum.elim (x S) (y j)) (xs := (default : Fin 0 → M))
  have h0 : e ∘ (default : Fin 0 → M) = (default : Fin 0 → N) :=
    funext fun i => Fin.elim0 i
  rw [h0, Sum.comp_elim] at hh
  exact hh.trans (h S j)
end Semantics

variable {σ : Signature.{v}} {A B : Type u} [AlgebraOf σ A]

def Abelian (σ : Signature.{v}) (A : Type u) [AlgebraOf σ A] : Prop :=
  ∀ a b : A, (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b → a = b

theorem abelian_iff : Abelian σ A ↔ TermAbelian σ A := by
  refine ⟨ActualDifferenceTerm.actual_term_abelian_of_zero_total_commutator, fun h => ?_⟩
  let e : Hom σ A A := ⟨id,fun _ _ => rfl⟩
  exact fun _ _ hab => Congruence.totalCommutator_le_of_modAbelian e.ker
    (e.ker_termAbelianModulo h) hab

variable {m r : ℕ}
def equation (t : Term σ (Fin m ⊕ Fin r)) :
    σ.actualFirstOrderLanguage.Formula (Fin m ⊕ (Fin r ⊕ Fin r)) :=
  (t.actualFirstOrderTerm.relabel (Sum.map id Sum.inl)).equal
    (t.actualFirstOrderTerm.relabel (Sum.map id Sum.inr))

theorem equation_atomic (t : Term σ (Fin m ⊕ Fin r)) : (equation t).IsAtomic :=
  .equal _ _

theorem equation_read (t : Term σ (Fin m ⊕ Fin r))
    (x : Fin m → A) (y z : Fin r → A) :
    (equation t).Realize (Sum.elim x (Sum.elim y z)) ↔
      t.eval (Sum.elim x y) = t.eval (Sum.elim x z) := by
  rw [equation, Language.Formula.realize_equal, Language.Term.realize_relabel,
    Language.Term.realize_relabel, Term.actualFirstOrderTerm_realize,
    Term.actualFirstOrderTerm_realize]
  have h₁ : Sum.elim x (Sum.elim y z) ∘ Sum.map id Sum.inl = Sum.elim x y :=
    funext fun i => by cases i <;> rfl
  have h₂ : Sum.elim x (Sum.elim y z) ∘ Sum.map id Sum.inr = Sum.elim x z :=
    funext fun i => by cases i <;> rfl
  rw [h₁,h₂]

/-- Universe lift only. The coordinates are exactly the n elements of Fin n. -/
abbrev Coord (n : ℕ) := ULift.{u} (Fin n)

def row {n : ℕ} (a b : Fin m → A) (S : Set (Fin n)) : Fin m → Coord.{u} n → A := by
  classical
  exact fun i p => if p.down ∈ S then b i else a i

def column {n : ℕ} (c d : Fin r → A) (j : Fin n) :
    Fin r ⊕ Fin r → Coord.{u} n → A :=
  Sum.elim (fun i _ => c i) (fun i p => if p.down = j then d i else c i)

/-- The literal complementary truth table in A^n, including the empty array. -/
theorem power_array (t : Term σ (Fin m ⊕ Fin r)) (a b : Fin m → A) (c d : Fin r → A)
    (ha : t.eval (Sum.elim a c) = t.eval (Sum.elim a d))
    (hb : t.eval (Sum.elim b c) ≠ t.eval (Sum.elim b d)) (n : ℕ) :
    ArrayAt (equation t) (row (n:=n) a b) (column c d) := by
  classical
  intro S j
  let x := row a b S
  let y : Fin r → Coord.{u} n → A := fun i _ => c i
  let z : Fin r → Coord.{u} n → A := fun i p => if p.down = j then d i else c i
  apply (equation_read t x y z).trans
  have read (p : Coord.{u} n) (w : Fin r → Coord.{u} n → A) :
      t.eval (Sum.elim x w) p =
        t.eval (Sum.elim (fun i => x i p) (fun i => w i p)) := by
    let ev : Hom σ (Coord.{u} n → A) A := ⟨fun f => f p, fun _ _ => rfl⟩
    exact (Term.eval_hom ev t (Sum.elim x w)).trans
      (congrArg t.eval (funext fun i => by cases i <;> rfl))
  constructor
  · intro he hj
    have hh := congrFun he (ULift.up j)
    rw [read,read] at hh
    exact hb (by simpa only [x, row, hj, ite_true, y, z] using hh)
  · intro hj
    funext p
    rw [read,read]
    by_cases h : p.down = j
    · simpa only [x, row, h, hj, ite_false, y, z, ite_true] using ha
    · simp only [y,z,h,ite_false]

variable [Finite A] [Nonempty A] [Finite σ.Op] [BooleanAlgebra B] [Nontrivial B]

/-- All three arrays are induced from the very same coordinates and tuples. -/
theorem embedded_arrays (hB : ∀ b : B, ¬ IsAtom b)
    (t : Term σ (Fin m ⊕ Fin r)) (a b : Fin m → A) (c d : Fin r → A)
    (ha : t.eval (Sum.elim a c) = t.eval (Sum.elim a d))
    (hb : t.eval (Sum.elim b c) ≠ t.eval (Sum.elim b d))
    (n : ℕ) (hn : 0 < n) :
    ∃ (D : Type u) (_ : σ.actualFirstOrderLanguage.Structure D),
      D ⊨ actualNativeNonemptyCompanionTheory σ A ∧
      ∃ (f : σ.actualFirstOrderLanguage.Embedding (Coord.{u} n → A) D)
        (g : σ.actualFirstOrderLanguage.Embedding (Coord.{u} n → A) (BooleanPower B A)),
        ArrayAt (equation t) (fun S => f ∘ row a b S) (fun j => f ∘ column c d j) ∧
        ArrayAt (equation t) (fun S => g ∘ row a b S) (fun j => g ∘ column c d j) := by
  have hR : IsResidualOf σ A (Coord.{u} n → A) :=
    ⟨Coord.{u} n, ⟨⟨⟨0,hn⟩⟩⟩, ⟨id,fun _ _ => rfl⟩, Function.injective_id⟩
  obtain ⟨D,s,hD,f,hf⟩ := actual_native_companion_cofinal hR
  let _ : AlgebraOf σ D := s
  let e := actualOrdinaryEmbedding f hf
  obtain ⟨g⟩ := finite_power_embedding (σ:=σ) (A:=A) hB n hn
  have h := power_array t a b c d ha hb n
  exact ⟨D,actualFirstOrderStructure,hD,e,g,
    h.map (equation_atomic t) e, h.map (equation_atomic t) g⟩

/-- One term chosen before the array size yields one stock atomic equality
witnessing IP in both original theories. -/
theorem common_atomic_ip (hB : ∀ b : B, ¬ IsAtom b) (h : ¬ Abelian σ A) :
    ∃ (k l : ℕ) (t : Term σ (Fin k ⊕ Fin l)) (a b : Fin k → A) (c d : Fin l → A),
      t.eval (Sum.elim a c) = t.eval (Sum.elim a d) ∧
      t.eval (Sum.elim b c) ≠ t.eval (Sum.elim b d) ∧
      (equation t).IsAtomic ∧
      (∀ n, ArrayAt (equation t) (row (n:=n) a b) (column c d)) ∧
      FormulaIP.{u,v} (actualNativeNonemptyCompanionTheory σ A) (equation t) ∧
      FormulaIP.{u,v} (actualAtomlessPowerTheory σ B A) (equation t) := by
  have hw : ∃ (k l : ℕ) (t : Term σ (Fin k ⊕ Fin l)) (a b : Fin k → A) (c d : Fin l → A),
      t.eval (Sum.elim a c) = t.eval (Sum.elim a d) ∧
      t.eval (Sum.elim b c) ≠ t.eval (Sum.elim b d) := by
    by_contra hn
    apply h
    apply abelian_iff.mpr
    intro k l t a b c d he
    exact Classical.byContradiction fun hne => hn ⟨k,l,t,a,b,c,d,he,hne⟩
  obtain ⟨k,l,t,a,b,c,d,ha,hb⟩ := hw
  refine ⟨k,l,t,a,b,c,d,ha,hb,equation_atomic t,power_array t a b c d ha hb,?_,?_⟩
  · intro n hn
    obtain ⟨D,s,hD,f,_,hf,_⟩ := embedded_arrays hB t a b c d ha hb n hn
    exact ⟨D,s,hD,_,_,hf⟩
  · intro n hn
    obtain ⟨_,_,_,_,g,_,hg⟩ := embedded_arrays hB t a b c d ha hb n hn
    refine ⟨BooleanPower B A,actualFirstOrderStructure,?_,_,_,hg⟩
    unfold actualAtomlessPowerTheory
    infer_instance

#print axioms stable_nip
#print axioms ArrayAt.map
#print axioms abelian_iff
#print axioms equation_atomic
#print axioms equation_read
#print axioms power_array
#print axioms embedded_arrays
#print axioms common_atomic_ip

end
end InvariantsUniversality.ResidualDetector.AtomicTest
