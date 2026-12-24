module
public import RationalReceiverExact
public import SingleTorsionStratumExact
public import ActualStratumDescentExact
public import FixedTorsionOutputExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical Coordinates LevelDivision.Code LevelDivision BigOperators Cardinal
open Function Set MeasureTheory Cardinal Coordinates SuccessiveRoots KunenBorel LevelDivision LevelDivision.Code
open IU.Root.Ch17.JointGroups
noncomputable section

abbrev RationalAxis := CantorLex →₀ ℚ
abbrev OneTorsionAxis := TorsionValues CantorLex × FactorialCompletion CantorLex

theorem fixed_zero_torsion_stage {K : Type}
    (hk : ℵ₀ ≤ #K) (hkc : #K ≤ Cardinal.continuum) (hK : Kunen K) (n : ℕ) :
    ∃ G : MultilinearMap ℤ (fun _ : Fin (n+1) => RationalAxis) FixedAmbient, Measurable G ∧
      ∀ (A : Fin (n+1) → Type) [∀ i, AddCommGroup (A i)], (∀ i, #(A i) ≤ #K) →
      ∀ f : MultilinearMap ℤ A FixedAmbient,
        (∀ K, ∅ ⊂ K → vanishesOn (fun i => sortedTorsionModule (A i)) f K) →
        ∃ e : ∀ i, A i →ₗ[ℤ] RationalAxis,
          (∀ i, ∀ a ∈ sortedTorsionModule (A i), e i a=0) ∧
          ∀ x, G (fun i => e i (x i)) = f x := by
  let : StandardBorelSpace FixedAmbient := fixedAmbient_standardBorel
  obtain ⟨G,hG,hU⟩ := rational_receiver_fixed hk hkc hK fixedAmbient_divisible fixedAmbient_add
    fixedAmbient_zsmul n
  refine ⟨G,hG,?_⟩
  intro A _ hA f hf
  let q (i : Fin (n+1)) := (QuotientAddGroup.mk' (torsionPart (A i))).toIntLinearMap
  have hq (i : Fin (n+1)) : Surjective (q i) := QuotientAddGroup.mk'_surjective _
  have hk' (x : ∀ i, A i) (i : Fin (n+1)) (hi : q i (x i)=0) : f x = 0 := by
    have h := (QuotientAddGroup.eq_zero_iff (N:=torsionPart (A i)) _).mp hi
    apply hf {i} Finset.empty_ssubset_singleton
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact h
  obtain ⟨g,hg⟩ := multilinear_descends_surjections f q hq hk'
  obtain ⟨p,hp⟩ := hU A hA g
  refine ⟨fun i => (p i).comp (q i),?_,?_⟩
  · intro i a ha
    change p i (q i a) = 0
    rw [show q i a = 0 from (QuotientAddGroup.eq_zero_iff _).mpr ha,map_zero]
  · intro x
    exact (hp (fun i => q i (x i))).trans (hg x)

def stratumMap_true (A : Type) [AddCommGroup A] (b : Bool) (h : b=true) :
    torsionPart A →ₗ[ℤ] actualStratum A b := by subst b; exact LinearMap.id

def stratumMap_false (A : Type) [AddCommGroup A] (b : Bool) (h : b=false) :
    (A ⧸ torsionPart A) →ₗ[ℤ] actualStratum A b := by subst b; exact LinearMap.id

theorem stratumMap_true_apply (A : Type) [AddCommGroup A] (b : Bool) (h : b=true)
    (t : torsionPart A) (x : actualCut A b) (he : t.val = x.val) :
    stratumMap_true A b h t = restrictStratum A b x := by
  subst b
  exact Subtype.ext he

theorem stratumMap_false_apply (A : Type) [AddCommGroup A] (b : Bool) (h : b=false) (x : actualCut A b) :
    stratumMap_false A b h (QuotientAddGroup.mk' (torsionPart A) x.val) = restrictStratum A b x := by
  subst b
  rfl

set_option maxHeartbeats 900000 in
theorem fixed_single_torsion_stage {K : Type}
    (hk : ℵ₀ ≤ #K) (hkc : #K ≤ Cardinal.continuum) (hK : Kunen K)
    {n : ℕ} (p : Fin (n+1)) :
    ∃ G : MultilinearMap ℤ (fun _ : Fin (n+1) => OneTorsionAxis) FixedAmbient,
      Measurable G ∧
      ∀ (A : Fin (n+1) → Type) [∀ i, AddCommGroup (A i)], (∀ i, #(A i) ≤ #K) →
      ∀ f : MultilinearMap ℤ A FixedAmbient,
        (∀ K, {p} ⊂ K → vanishesOn (fun i => sortedTorsionModule (A i)) f K) →
        ∃ e : ∀ i, A i →ₗ[ℤ] OneTorsionAxis,
          (∀ i ∉ ({p} : Finset (Fin (n+1))), ∀ a ∈ sortedTorsionModule (A i), e i a=0) ∧
          ∀ x, (∀ i ∈ ({p} : Finset (Fin (n+1))), x i ∈ sortedTorsionModule (A i)) →
            G (fun i => e i (x i)) = f x := by
  let Dt := TorsionValues CantorLex
  let : StandardBorelSpace Dt := codedFinsupp_standardBorel cantorLex_measurable_lt
  let Y := OneTorsionAxis
  let R := FactorialCompletion CantorLex
  have ha : Measurable (fun z : Dt × Dt => z.1+z.2) :=
    codedFinsupp_add_measurable cantorLex_measurable_lt
  have hz : Measurable (fun z : ℤ×Dt => z.1 • z.2) :=
    codedFinsupp_zsmul_measurable cantorLex_measurable_lt
  obtain ⟨B,hB,hU⟩ := fixed_single_torsion_stratum hk hkc hK (torsionValues_divisible CantorLex) ha hz n
  let C : (Dt × R) →ₗ[ℤ] MultilinearMap ℤ (fun _ : Fin n => Dt × R) Dt :=
    (MultilinearMap.compLinearMapₗ (fun _ : Fin n => LinearMap.snd ℤ Dt R)).comp
      (B.comp (LinearMap.fst ℤ Dt R))
  let H₀ := LinearMap.uncurryMid (R:=ℤ) (M:=fun _ : Fin (n+1) => Dt × R) (M₂:=Dt) p C
  let G : MultilinearMap ℤ (fun _ : Fin (n+1) => Y) FixedAmbient :=
    (embedTorsion : Dt →+ FixedAmbient).toIntLinearMap.compMultilinearMap H₀
  have hG (x : Fin (n+1) → Y) :
      G x = embedTorsion (B (x p).1 (fun k => (x (p.succAbove k)).2)) := rfl
  refine ⟨G,?_,?_⟩
  · rw [show (G : (Fin (n+1) → Y) → FixedAmbient) =
      (fun x => embedTorsion (B (x p).1 (fun k => (x (p.succAbove k)).2))) from funext hG]
    exact embedTorsion_measurable.comp (hB.comp (((measurable_pi_apply p).fst).prodMk
      (Measurable.of_eval fun k => (measurable_pi_apply (p.succAbove k)).snd)))
  · intro A _ hA f hv
    let J : Finset (Fin (n+1)) := {p}
    let b (i : Fin (n+1)) := decide (i∈J)
    obtain ⟨g,hg⟩ := descends_actual_stratum A J f hv
    have hbP : b p = true := decide_eq_true (Finset.mem_singleton_self p)
    have hbN (i : Fin n) : b (p.succAbove i) = false :=
      decide_eq_false (fun h => p.succAbove_ne i (Finset.mem_singleton.mp h))
    let Q (i : Fin n) := A (p.succAbove i) ⧸ torsionPart (A (p.succAbove i))
    let q (i : Fin n) := QuotientAddGroup.mk' (torsionPart (A (p.succAbove i)))
    let TG := torsionPart (A p)
    let V := (projectTorsion : FixedAmbient →+ Dt).toIntLinearMap.compMultilinearMap g
    let Pb := stratumMap_true (A p) (b p) hbP
    let Nb (i : Fin n) := stratumMap_false (A (p.succAbove i)) (b (p.succAbove i)) (hbN i)
    let g' : TG →ₗ[ℤ] MultilinearMap ℤ Q Dt :=
      (MultilinearMap.compLinearMapₗ Nb).comp ((V.curryMid p).comp Pb)
    have hTG : #TG ≤ #K := (Cardinal.mk_subtype_le _).trans (hA p)
    have hQ (i : Fin n) : #(Q i) ≤ #K :=
      (Cardinal.mk_le_of_surjective (QuotientAddGroup.mk'_surjective _)).trans (hA (p.succAbove i))
    obtain ⟨a,c,hg'⟩ := hU TG Q hTG hQ (actualStratum_torsion (A p))
      (fun i => actualStratum_free (A (p.succAbove i))) g'
    obtain ⟨d,hd⟩ := divisible_extend (torsionValues_divisible CantorLex) (torsionPart (A p)).subtype
      Subtype.val_injective a
    let F₀ := (LinearMap.inl ℤ Dt R).comp d.toIntLinearMap
    let F₁ (i : Fin n) :=
      (LinearMap.inr ℤ Dt R).comp ((c i).comp (q i)).toIntLinearMap
    let e (i : Fin (n+1)) : A i →ₗ[ℤ] Y := p.insertNth (α := fun j => A j →ₗ[ℤ] Y) F₀ F₁ i
    refine ⟨e,?_,?_⟩
    · intro i hi x hx
      obtain hei | ⟨k,hei⟩ := Fin.eq_self_or_eq_succAbove p i
      · exact (hi (Finset.mem_singleton.mpr hei)).elim
      · subst i
        have hx' : q k x = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hx
        simp only [e,Fin.insertNth_apply_succAbove]
        change (0,(c k) (q k x)) = (0:Y)
        rw [hx',map_zero]
        rfl
    · intro x hx
      let xp : TG := ⟨x p,hx p (Finset.mem_singleton_self p)⟩
      let xq (i : Fin n) := q i (x (p.succAbove i))
      let z (i : Fin (n+1)) : actualCut (A i) (b i) := ⟨x i,by
        by_cases hi : i∈J
        · have hh : b i = true := decide_eq_true hi
          rw [hh]
          exact hx i hi
        · have hh : b i = false := decide_eq_false hi
          rw [hh]
          exact Submodule.mem_top⟩
      rw [hG]
      have h0 : (e p (x p)).1 = a xp := by
        simp only [e,Fin.insertNth_apply_same]
        exact hd xp
      have h1 : (fun k => (e (p.succAbove k) (x (p.succAbove k))).2) = fun k => c k (xq k) := by
        funext k
        simp only [e,Fin.insertNth_apply_succAbove]
        rfl
      rw [h0,h1,hg']
      have harg : (p.insertNth (Pb xp) (fun i => Nb i (xq i))) =
          fun i => restrictStratum (A i) (b i) (z i) := by
        funext i
        refine Fin.succAboveCases p ?_ (fun k => ?_) i
        · simp only [Fin.insertNth_apply_same]
          exact stratumMap_true_apply _ _ hbP xp (z p) rfl
        · simp only [Fin.insertNth_apply_succAbove]
          exact stratumMap_false_apply _ _ (hbN k) (z (p.succAbove k))
      change embedTorsion (projectTorsion (g (p.insertNth (Pb xp) (fun i => Nb i (xq i))))) = f x
      rw [harg,hg]
      exact embedProject_multilinear_at_torsion f x p (hx p (Finset.mem_singleton_self p))

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.fixed_single_torsion_stage
#print axioms InvariantsUniversality.BorelTensors.fixed_zero_torsion_stage

