module
public import SKColdPairedTraceWeights

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped BigOperators ENNReal Classical
namespace SKCold.Current

variable {T L R : Type}

def TraceColorFiber (k : T → ℕ) (P : UpCount k → Prop) (u : UpCount k) :=
  {c : Copies k → Parity // (∀ t, orbitCurrent k c t=(u t:ℕ)) ∧ P u}

def traceColorSplitEquiv (k : T → ℕ) (P : UpCount k → Prop) :
    {c : Copies k → Parity // P (upCount k c)} ≃ Σ u : UpCount k, TraceColorFiber k P u := by
  refine {
    toFun := fun c => ⟨upCount k c.val, ⟨c.val, (fun _ => rfl), c.property⟩⟩
    invFun := fun p => ⟨p.2.val,?_⟩
    left_inv := fun _c => Subtype.ext rfl
    right_inv := ?_ }
  · have he : upCount k p.2.val=p.1 :=
      funext fun t => Fin.ext (p.2.property.1 t)
    rw [he]
    exact p.2.property.2
  · rintro ⟨u,c⟩
    have he : upCount k c.val=u := funext fun t => Fin.ext (c.property.1 t)
    apply Sigma.ext he
    refine (Subtype.heq_iff_coe_eq ?_).2 rfl
    intro f
    change ((∀ t, orbitCurrent k f t=(upCount k c.val t:ℕ)) ∧ P (upCount k c.val)) ↔
      ((∀ t, orbitCurrent k f t=(u t:ℕ)) ∧ P u)
    rw [he]

theorem traceColorFiber_card [Fintype T] (k : T → ℕ) (P : UpCount k → Prop) (u : UpCount k) :
    Nat.card (TraceColorFiber k P u) =
      if P u then ∏ t, Nat.choose (k t) (u t : ℕ) else 0 := by
  by_cases h : P u
  · rw [if_pos h,←orbitSplitProduct_card k (fun t => (u t:ℕ))]
    exact Nat.card_congr
      { toFun := fun c => ⟨c.val,c.property.1⟩
        invFun := fun c => ⟨c.val,c.property,h⟩
        left_inv := fun _c => Subtype.ext rfl
        right_inv := fun _c => Subtype.ext rfl }
  · rw [if_neg h]
    have hEmpty : IsEmpty (TraceColorFiber k P u) := ⟨fun c => h c.property.2⟩
    exact Nat.card_of_isEmpty

/-- Number of labeled color assignments over any exact whole-graph source
filter (or any other predicate of the two reconstructed current counts). -/
theorem traceColor_card [Fintype T] (k : T → ℕ) (P : UpCount k → Prop) :
    Nat.card {c : Copies k → Parity // P (upCount k c)} =
      ∑ u : UpCount k, if P u then ∏ t, Nat.choose (k t) (u t : ℕ) else 0 := by
  have hfinite (u : UpCount k) : Finite (TraceColorFiber k P u) :=
    Finite.of_injective (fun c : TraceColorFiber k P u => c.val) Subtype.val_injective
  let : ∀ u : UpCount k, Finite (TraceColorFiber k P u) := hfinite
  rw [Nat.card_congr (traceColorSplitEquiv k P),Nat.card_sigma]
  exact Finset.sum_congr rfl (fun u _ => traceColorFiber_card k P u)

def PairedTrace.filteredMass [Fintype L] [Fintype R] [Fintype T]
    (D : PairedTrace T L R) (J : L → ℝ) (K : R → ℝ) (P : UpCount D.cap → Prop) : ℝ :=
  ∑ u : UpCount D.cap, if P u then
    currentW J (D.build u).1*currentW K (D.build u).2 else 0

/-- Exact finite weighted transcript disintegration, without a normalization
or count cap beyond the transcript's literal observed totals. -/
theorem PairedTrace.filteredMass_eq_color [Fintype L] [Fintype R] [Fintype T]
    (D : PairedTrace T L R) (J : L → ℝ) (K : R → ℝ)
    (hJ : ∀ t, J (D.left t)=K (D.right t)) (P : UpCount D.cap → Prop) :
    D.filteredMass J K P =
      (Nat.card {c : Copies D.cap → Parity // P (upCount D.cap c)} : ℝ)*D.commonWeight J K := by
  rw [traceColor_card,Nat.cast_sum,Finset.sum_mul]
  unfold PairedTrace.filteredMass
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : P u
  · rw [if_pos h,if_pos h,D.pairWeight_split J K hJ u,Nat.cast_prod]
  · simp [h]

end SKCold.Current
end

#print axioms SKCold.Current.traceColor_card
#print axioms SKCold.Current.PairedTrace.filteredMass_eq_color
