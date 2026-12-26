import IU491FreeBits

open InvariantsUniversality.JPCube
open InvariantsUniversality.JPCube.Effective

universe u
example : ∀ {J : Type u} [Countable J] {col : ℕ → J}, ColumnInfinite col → ∀ {A : Set Cantor},
    (MeasurableSet A →
      ((¬ IsMeagre A → ∃ a : Cantor, ∃ F : Set ℕ, LocalFree col F ∧ cube a F ⊆ A) ∧
       (0 < fairHaar A → ∃ a : Cantor, ∃ F : Set ℕ, LocalFree col F ∧ cube a F ⊆ A))) ∧
    (LightfaceDelta11 A → RecursiveColumns col →
      ((¬ IsMeagre A → ∃ a : Cantor, ∃ F : Set ℕ,
          LocalFree col F ∧ cube a F ⊆ A ∧ Hyperarithmetic (assignment a F)) ∧
       (0 < fairHaar A → ∃ a : Cantor, ∃ F : Set ℕ,
          LocalFree col F ∧ cube a F ⊆ A ∧ Hyperarithmetic (assignment a F)))) :=
  @InvariantsUniversality.JPCube.printed_free_bits_4_9_1.{u}

example : BorelSpace Cantor := inferInstance
example (col : ℕ → ℕ) (h : Computable col) : RecursiveColumns col :=
  recursiveColumns_of_computable h
example (f : ℕ → Option Bool) (i : ℕ) (v : Option Bool) :
    graphTest f (Nat.pair i (Encodable.encode v)) ↔ f i = v := by
  simp [graphTest, Encodable.encode_injective.eq_iff]
example (a : Cantor) (F : Set ℕ) (i : ℕ) : assignment a F i = none ↔ i ∈ F := by
  classical
  by_cases hi : i ∈ F <;> simp [assignment, hi]
example (a : Cantor) (F : Set ℕ) (i : ℕ) (v : Bool) :
    assignment a F i = some v ↔ i ∉ F ∧ a i = v := by
  classical
  by_cases hi : i ∈ F <;> simp [assignment, hi]

#check @InvariantsUniversality.JPCube.printed_free_bits_4_9_1
