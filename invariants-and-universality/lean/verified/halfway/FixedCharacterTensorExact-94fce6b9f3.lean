module
public import IntegerWordTensorExact
public import FiniteBorelPaletteReaderExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical BigOperators LevelDivision.Code LevelDivision Cardinal
open Function Set MeasureTheory Cardinal KunenBorel LevelDivision LevelDivision.Code
noncomputable section

theorem integerWordTensor_map {r : ℕ} {I : Fin r → Type*} {D E : Type*}
    [AddCommGroup D] [AddCommGroup E]
    (T : (∀ i, I i) → D) (u : D →ₗ[ℤ] E) :
    ∀ x, u (integerWordTensor T x) = integerWordTensor (u ∘ T) x := by
  intro x
  have he (i : Fin r) : ∑ j ∈ (x i).support, Finsupp.single j (x i j) = x i :=
    Finsupp.sum_single (x i)
  rw [← funext he,(integerWordTensor T).map_sum_finset,(integerWordTensor (u ∘ T)).map_sum_finset,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integerWordTensor_single,integerWordTensor_single,map_smul]
  rfl

def characterTensor {C D : Type} [AddCommGroup C] [AddCommGroup D] (s : ℕ)
    (T : (Fin s → CantorLex) → CantorLex → CharacterCode C D) :
    (CantorLex →₀ C) →ₗ[ℤ] MultilinearMap ℤ (fun _ : Fin s => CantorLex →₀ ℤ) D :=
  multilinearToLinearFlip
    (integerWordTensor (fun j => (charWordEval (T j)).toIntLinearMap))

theorem characterTensor_value {C D : Type} [AddCommGroup C] [AddCommGroup D] {s : ℕ}
    (T : (Fin s → CantorLex) → CantorLex → CharacterCode C D)
    (x : CantorLex →₀ C) (y : Fin s → CantorLex →₀ ℤ) :
    characterTensor s T x y = integerWordTensor (fun j => charWordEval (T j) x) y := by
  let ev : ((CantorLex →₀ C) →ₗ[ℤ] D) →ₗ[ℤ] D := LinearMap.applyₗ x
  exact integerWordTensor_map _ ev y

theorem characterTensor_measurable {C D : Type} [AddCommGroup C] [AddCommGroup D]
    [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] [MeasurableSpace D]
    {s : ℕ} (T : (Fin s → CantorLex) → CantorLex → CharacterCode C D)
    (hT : Measurable (fun z : (Fin s → CantorLex) × CantorLex => T z.1 z.2))
    (ha : Measurable (fun z : D×D => z.1+z.2))
    (hs : Measurable (fun z : ℤ×D => z.1 • z.2)) :
    Measurable (fun q : (CantorLex →₀ C) × (Fin s → CantorLex →₀ ℤ) => characterTensor s T q.1 q.2) := by
  let J := Fin s → CantorLex
  let S := CantorLex →₀ C
  let W := Fin s → CantorLex →₀ ℤ
  have h : Measurable (fun z : J × S => charWordEval (T z.1) z.2) :=
    charWordEval_joint_measurable (I:=CantorLex) (P:=J) (C:=C) (D:=D) T hT ha
  let U (x : S) (j : J) : D := charWordEval (T j) x
  have hb : Measurable (fun q : S × J => U q.1 q.2) :=
    h.comp (measurable_snd.prodMk measurable_fst)
  have hB : Measurable (fun q : S × W => integerWordTensor (U q.1) q.2) :=
    integerWordTensor_param_measurable U hb ha hs
  have eq : (fun q : S × W => characterTensor s T q.1 q.2) =
      fun q : S × W => integerWordTensor (U q.1) q.2 :=
    funext fun q => characterTensor_value T q.1 q.2
  exact eq.symm ▸ hB

theorem fixed_characterTensor {K C D : Type} [AddCommGroup C] [AddCommGroup D]
    [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C]
    [MeasurableSpace D] [StandardBorelSpace D]
    (hk : ℵ₀ ≤ #K) (hkc : #K ≤ Cardinal.continuum) (hK : Kunen K)
    (ha : Measurable (fun z : D×D => z.1+z.2))
    (hs : Measurable (fun z : ℤ×D => z.1 • z.2)) (n : ℕ) :
    ∃ T : (Fin n → CantorLex) → CantorLex → CharacterCode C D,
      Measurable (fun q : (CantorLex →₀ C) × (Fin n → CantorLex →₀ ℤ) => characterTensor n T q.1 q.2) ∧
      ∀ (I : Type) (J : Fin n → Type), #I ≤ #K → (∀ i, #(J i) ≤ #K) →
        ∀ c : (∀ i, J i) → I → CharacterCode C D,
        ∃ e : I ↪ CantorLex, ∃ p : ∀ i, J i ↪ CantorLex,
          ∀ j a, T (fun i => p i (j i)) (e a) = c j a := by
  let P := CharacterCode C D
  let : StandardBorelSpace P := characterCode_standardBorel ha
  let : Nonempty P := ⟨(characterCodeEquiv C D).symm 0⟩
  obtain ⟨E,hE,hU⟩ := finite_borel_palette_reader hk hkc hK n P
  let T (l : Fin n → CantorLex) (a : CantorLex) := E (Fin.cons (ofLex a) (fun i => ofLex (l i)))
  have hOf : Measurable (ofLex : CantorLex → Cantor) := comap_measurable _
  have ht : Measurable (fun q : (Fin n → CantorLex) × CantorLex => T q.1 q.2) := by
    apply hE.comp
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero,Function.comp_def] using hOf.comp (measurable_snd :
        Measurable (Prod.snd : (Fin n → CantorLex) × CantorLex → CantorLex))
    · simpa only [Fin.cons_succ,Function.comp_def] using hOf.comp ((measurable_pi_apply j).comp
        (measurable_fst : Measurable (Prod.fst : (Fin n → CantorLex) × CantorLex → Fin n → CantorLex)))
  refine ⟨T,characterTensor_measurable T ht ha hs,?_⟩
  intro I J hi hj c
  let axes : Fin (n+1) → Type := Fin.cons I J
  have haxes (i : Fin (n+1)) : #(axes i) ≤ #K := Fin.cases (by simpa [axes] using hi)
    (fun j => by simpa [axes] using hj j) i
  let entries (z : ∀ i, axes i) := c (Fin.tail z) (z 0)
  obtain ⟨p,hp⟩ := hU axes haxes entries
  let k (i : Fin (n+1)) : axes i ↪ CantorLex := ⟨fun x => toLex (p i x),(toLex : Cantor ≃ CantorLex).injective.comp (p i).injective⟩
  let e : I ↪ CantorLex := k 0
  let l (i : Fin n) : J i ↪ CantorLex := k i.succ
  refine ⟨e,l,fun j a => ?_⟩
  let z : ∀ i, axes i := Fin.cons (α := axes) a j
  have z0 : z 0 = (show axes 0 from a) := Fin.cons_zero (α := axes) a j
  have zt : Fin.tail z = (show (i : Fin n) → axes i.succ from j) :=
    Fin.tail_cons (α := axes) a j
  have pEq : Fin.cons (ofLex (e a)) (fun i => ofLex (l i (j i))) =
      fun i => p i (z i) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [Fin.cons_zero]
      exact congrArg (p 0) z0.symm
    · rw [Fin.cons_succ]
      exact congrArg (p k.succ) (congrFun zt k).symm
  change E _ = c j a
  rw [pEq,hp]
  change c (Fin.tail z) (z 0) = c j a
  exact congrArg₂ c zt z0

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.fixed_characterTensor
