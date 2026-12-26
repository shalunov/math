import IU311ShapeExtension

open Set Function
open InvariantsUniversality.GregoryFragment
open IU311FiniteSymbols IU311OrdinalReadout IU311ShapeExtension
open scoped Classical IU311FiniteSymbols

namespace IU311RepeatedSymbols

/-- A fresh input symbol for every finite support *and* index. The
index is read by the position of the initial zero, not the physical
pool index. This distinction is needed for infinite support blocks. -/
def prependNumber (k : ℕ) (x : Cantor) : Cantor :=
  fun n => if n<k then true else if n=k then false else x (n-k-1)

theorem prependNumber_measurable (k : ℕ) : Measurable (prependNumber k) := by
  refine measurable_pi_iff.mpr fun n => ?_
  change Measurable (fun x : Cantor => if n<k then true else if n=k then false else x (n-k-1))
  by_cases h : n<k
  · simp only [ite_eq_left h]
    exact measurable_const
  · by_cases e : n=k
    · simp only [ite_eq_right h,ite_eq_left e]
      exact measurable_const
    · simp only [ite_eq_right h,ite_eq_right e]
      exact measurable_pi_apply _

theorem prependNumber_injective : Injective (fun p : ℕ × Cantor => prependNumber p.1 p.2) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ eq
  have ab : a=b := by
    rcases lt_trichotomy a b with h|h|h
    · have v := congrFun eq a
      simp [prependNumber,h] at v
    · exact h
    · have v := congrFun eq b
      simp [prependNumber,h] at v
  subst b
  refine Prod.ext ?_ ?_
  · rfl
  funext n
  have v := congrFun eq (a+1+n)
  have h1 : ¬ a+1+n < a := by omega
  have h2 : a+1+n ≠ a := by omega
  have h3 : a+1+n-a-1 = n := by omega
  simpa only [prependNumber,ite_eq_right h1,ite_eq_right h2,h3] using v

noncomputable def symbol (F : Finset Cantor) (k : ℕ) : Cantor := prependNumber k (code F)

theorem symbol_injective : Injective (fun p : Finset Cantor × ℕ => symbol p.1 p.2) := by
  intro a b e
  have h : (a.2,code a.1) = (b.2,code b.1) := prependNumber_injective e
  exact Prod.ext (code_injective (Prod.mk.inj h).2) (Prod.mk.inj h).1

def supportSymbols (S : Set Cantor) : Set Cantor :=
  {r | ∃ F : Finset Cantor, (↑F : Set Cantor) ⊆ S ∧ ∃ k, symbol F k = r}

theorem symbol_mem (S : Set Cantor) (F : Finset Cantor) (k : ℕ) :
    symbol F k ∈ supportSymbols S ↔ (↑F : Set Cantor) ⊆ S := by
  constructor
  · rintro ⟨G,hG,j,eq⟩
    exact (Prod.mk.inj (symbol_injective eq)).1 ▸ hG
  · exact fun h => ⟨F,h,k,rfl⟩

theorem independent_over_support (S : Set Cantor) (F : Finset Cantor) (h : (↑F : Set Cantor) ⊆ S) :
    (range (symbol F)).Infinite ∧ range (symbol F) ⊆ supportSymbols S := by
  have hi : Injective (symbol F) := by
    intro a b eq
    have h : (F,a) = (F,b) := symbol_injective (a₁ := (F,a)) (a₂ := (F,b)) eq
    exact (Prod.mk.inj h).2
  refine ⟨infinite_range_of_injective hi,?_⟩
  intro z hz
  obtain ⟨k,hk⟩ := hz
  rw [← hk]
  exact (symbol_mem S F k).mpr h

noncomputable def repeatLift (q : Padded) : Padded :=
  fun i => some (symbol (collect q (decodeList (Nat.unpair i).2)) (Nat.unpair i).1)

theorem repeatLift_measurable : Measurable repeatLift := by
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_some.comp ((prependNumber_measurable (Nat.unpair i).1).comp
    (measurable_code_collect (decodeList (Nat.unpair i).2)))

theorem repeatLift_read (q : Padded) : denote (repeatLift q) = supportSymbols (denote q) := by
  ext r
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨collect q (decodeList (Nat.unpair i).2),?_,(Nat.unpair i).1,Option.some.inj hi⟩
    intro y hy
    obtain ⟨j,_,hj⟩ := (mem_collect _ _ _).mp hy
    exact ⟨j,hj⟩
  · rintro ⟨F,hF,k,rfl⟩
    obtain ⟨l,hl⟩ := collect_exact q F hF
    exact ⟨Nat.pair k (Encodable.encode l),by simp [repeatLift,decodeList,Nat.unpair_pair,hl]⟩

theorem supportSymbols_countable {S : Set Cantor} (hS : S.Countable) : (supportSymbols S).Countable := by
  obtain ⟨q,rfl⟩ := exists_denote hS
  rw [← repeatLift_read]
  exact denote_countable _

noncomputable def repeatEmbedding : Xh ↪ Xh where
  toFun S := ⟨supportSymbols S.val,supportSymbols_countable S.property⟩
  inj' S T h := by
    apply Subtype.ext
    ext x
    have e : supportSymbols S.val = supportSymbols T.val := congrArg Subtype.val h
    have hST (V : Xh) : symbol {x} 0 ∈ supportSymbols V.val ↔ x ∈ V.val := by
      rw [symbol_mem]
      simp
    exact (hST S).symm.trans ((congrArg (fun R : Set Cantor => symbol {x} 0 ∈ R) e).to_iff.trans (hST T))

theorem symbol_column {n : ℕ} (s : Fin n → Xh) (F : Finset Cantor) (k : ℕ) :
    pointColumn (fun i => (repeatEmbedding (s i)).val) (symbol F k) =
      meetColumn (fun i => (s i).val) F :=
  Set.ext fun i => symbol_mem (s i).val F k

theorem shape_preserved {n : ℕ} (s : Fin n → Xh) :
    shape (repeatEmbedding ∘ s) = shape s := by
  apply le_antisymm
  · apply shape_mono_points
    intro r
    change pointColumn (fun i => (repeatEmbedding (s i)).val) r ∈ shape s
    by_cases h : ∃ (F : Finset Cantor) (k : ℕ), symbol F k = r
    · obtain ⟨F,k,rfl⟩ := h
      rw [symbol_column]
      exact mem_insert_of_mem _ (mem_range_self F)
    · have e : pointColumn (fun i => (repeatEmbedding (s i)).val) r = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro i ⟨F,_,k,hk⟩
        exact h ⟨F,k,hk⟩
      rw [e]
      exact mem_insert ∅ _
  · intro A hA
    rcases mem_insert_iff.mp hA with rfl|⟨F,rfl⟩
    · exact mem_insert ∅ _
    · rw [← symbol_column s F 0]
      exact point_belongs_to_shape (repeatEmbedding ∘ s) _

end IU311RepeatedSymbols

#print axioms IU311RepeatedSymbols.independent_over_support
#print axioms IU311RepeatedSymbols.repeatLift_read
#print axioms IU311RepeatedSymbols.shape_preserved
