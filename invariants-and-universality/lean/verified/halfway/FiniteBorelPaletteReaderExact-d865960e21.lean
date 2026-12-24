module
public import KunenBorelShiftForwardExact
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section
namespace InvariantsUniversality.KunenBorel
open scoped Cardinal Classical
open Set MeasureTheory Cardinal
noncomputable section

def tupleHeadTail {n : ℕ} (X : Fin (n+1) → Type) :
    ((i : Fin (n+1)) → X i) ≃ (X 0 × ((i : Fin n) → X i.succ)) where
  toFun z := (z 0, Fin.tail z)
  invFun z := Fin.cons z.1 z.2
  left_inv := Fin.cons_self_tail
  right_inv z := by
    change (Fin.cons z.1 z.2 0, Fin.tail (Fin.cons z.1 z.2)) = z
    rw [Fin.cons_zero,Fin.tail_cons]

theorem finite_axes_cardinal {k : Cardinal.{0}} (hk : ℵ₀ ≤ k) (n : ℕ)
    (X : Fin n → Type) (hX : ∀ i, #(X i) ≤ k) : #((i : Fin n) → X i) ≤ k := by
  induction n with
  | zero =>
    have : Subsingleton ((i : Fin 0) → X i) := ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
    exact (Cardinal.le_one_iff_subsingleton.mpr ‹Subsingleton _›).trans (Cardinal.one_le_aleph0.trans hk)
  | succ n ih =>
    rw [Cardinal.mk_congr (tupleHeadTail X),Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact (mul_le_mul' (hX 0) (ih _ (fun i => hX i.succ))).trans_eq (Cardinal.mul_eq_self hk)

theorem separate_realDecoder {A B C : Type} {R : Set (Cantor×Cantor)} (h : Decoder A R)
    (e : B ↪ A) (f : C ↪ A) (g : B → C → Cantor) :
    ∃ p : B → Cantor, ∃ q : C → Cantor, ∀ x y, realDecoder R (p x) (q y) = g x y := by
  let G : A × A → Cantor := Function.extend (fun z : B × C => (e z.1,f z.2))
    (fun z => g z.1 z.2) (fun _ _ => false)
  have hG (x y) : G (e x,f y) = g x y :=
    Function.Injective.extend_apply
      (fun z z' hz => Prod.ext (e.injective (congrArg Prod.fst hz)) (f.injective (congrArg Prod.snd hz)))
      _ _ (x,y)
  obtain ⟨s,hs⟩ := realDecoder_factors h G
  exact ⟨s ∘ e,s ∘ f,fun x y => (hs (e x) (f y)).trans (hG x y)⟩

def finiteCantorReader (R : Set (Cantor × Cantor)) :
    (n : ℕ) → (Fin (n+1) → Cantor) → Cantor
  | 0, z => z 0
  | n+1, z => realDecoder R (z 0) (finiteCantorReader R n (Fin.tail z))

theorem finiteCantorReader_measurable (R : Set (Cantor×Cantor)) (hm : MeasurableSet R) (n : ℕ) :
    Measurable (finiteCantorReader R n) := by
  induction n with
  | zero => exact measurable_pi_apply 0
  | succ n ih =>
    have ht : Measurable (fun z : Fin (n+2) → Cantor => (Fin.tail z : Fin (n+1) → Cantor)) :=
      Measurable.of_eval (fun i => measurable_pi_apply i.succ)
    change Measurable (fun z : Fin (n+2) → Cantor => realDecoder R (z 0) (finiteCantorReader R n (Fin.tail z)))
    exact (realDecoder_measurable R hm).comp ((measurable_pi_apply 0).prodMk (ih.comp ht))

theorem finiteCantorReader_factors {A : Type} (hA : ℵ₀ ≤ #A)
    {R : Set (Cantor×Cantor)} (h : Decoder A R) (n : ℕ)
    (X : Fin (n+1) → Type) (hX : ∀ i, #(X i) ≤ #A) (G : ((i : Fin (n+1)) → X i) → Cantor) :
    ∃ l : (i : Fin (n+1)) → X i → Cantor,
      ∀ z, finiteCantorReader R n (fun i => l i (z i)) = G z := by
  induction n with
  | zero =>
    let l (x : X 0) := G (Fin.cons x (fun j => Fin.elim0 j))
    refine ⟨Fin.cons (α := fun i => X i → Cantor) l (fun j => Fin.elim0 j),fun z => ?_⟩
    change (Fin.cons (α := fun i => X i → Cantor) l (fun j => Fin.elim0 j)) 0 (z 0) = G z
    rw [Fin.cons_zero]
    apply congrArg G
    have te : (fun j : Fin 0 => Fin.elim0 j : (j : Fin 0) → X j.succ) = Fin.tail z :=
      funext fun j => Fin.elim0 j
    change Fin.cons (z 0) (fun j => Fin.elim0 j) = z
    rw [te,Fin.cons_self_tail]
  | succ n ih =>
    let X' (i : Fin (n+1)) := X i.succ
    have hX' : ∀ i, #(X' i) ≤ #A := fun i => hX i.succ
    obtain ⟨e⟩ := (Cardinal.le_def (X 0) A).mp (hX 0)
    obtain ⟨f⟩ := (Cardinal.le_def ((i : Fin (n+1)) → X' i) A).mp (finite_axes_cardinal hA _ X' hX')
    obtain ⟨p,q,hpq⟩ := separate_realDecoder h e f (fun x y => G (Fin.cons x y))
    obtain ⟨l,hl⟩ := ih X' hX' q
    refine ⟨Fin.cons (α := fun i => X i → Cantor) p l,fun z => ?_⟩
    have e₀ : Fin.cons (α := fun i => X i → Cantor) p l 0 (z 0) = p (z 0) := congrFun (Fin.cons_zero (α := fun i => X i → Cantor) p l) (z 0)
    have e₁ : Fin.tail (fun i => Fin.cons (α := fun i => X i → Cantor) p l i (z i)) = fun i => l i (Fin.tail z i) := by
      funext i
      exact congrFun (Fin.cons_succ (α := fun i => X i → Cantor) p l i) (z i.succ)
    rw [finiteCantorReader,e₀,e₁,hl,hpq,Fin.cons_self_tail]

theorem finite_borel_palette_reader {A : Type} (hA : ℵ₀ ≤ #A) (hAc : #A ≤ Cardinal.continuum)
    (hK : Kunen A) (n : ℕ) (P : Type) [MeasurableSpace P] [StandardBorelSpace P] [Nonempty P] :
    ∃ E : (Fin (n+1) → Cantor) → P, Measurable E ∧
      ∀ (X : Fin (n+1) → Type), (∀ i, #(X i) ≤ #A) → ∀ G : ((i : Fin (n+1)) → X i) → P,
      ∃ l : (i : Fin (n+1)) → X i ↪ Cantor, ∀ z, E (fun i => l i (z i)) = G z := by
  obtain ⟨R,hm,hr⟩ := kunen_single_decoder A hK
  obtain ⟨f,hf,hInj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated P
  let emb := hf.measurableEmbedding hInj
  let E (z : Fin (n+1) → Cantor) := emb.invFun (finiteCantorReader R n (fun i => cantorRow (z i) 0))
  refine ⟨E, emb.measurable_invFun.comp ((finiteCantorReader_measurable R hm n).comp
    (Measurable.of_eval fun i => (cantorRow_measurable 0).comp (measurable_pi_apply i))),?_⟩
  intro X hX G
  obtain ⟨l,hl⟩ := finiteCantorReader_factors hA hr n X hX (f ∘ G)
  have ht (i : Fin (n+1)) : Nonempty (X i ↪ Cantor) :=
    (Cardinal.le_def _ _).mp (((hX i).trans hAc).trans_eq cantor_cardinal.symm)
  let tag i := (ht i).some
  let c (i : Fin (n+1)) (x : X i) := packPair (l i x) (tag i x)
  have hc (i : Fin (n+1)) : Function.Injective (c i) := by
    intro x y h
    apply (tag i).injective
    simpa [c] using congrArg (fun z => cantorRow z 1) h
  refine ⟨fun i => ⟨c i,hc i⟩,fun z => ?_⟩
  change emb.invFun (finiteCantorReader R n (fun i => cantorRow (c i (z i)) 0)) = G z
  simp only [c,packPair_zero,hl,Function.comp_apply]
  exact emb.leftInverse_invFun _

end
end InvariantsUniversality.KunenBorel

#print axioms InvariantsUniversality.KunenBorel.finite_borel_palette_reader
