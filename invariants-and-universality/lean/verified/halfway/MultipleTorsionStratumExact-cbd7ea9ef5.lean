module
public import MixedCyclicGuestFrameExact
public import FixedTwoTorsionCompletionExact
public import TwoAnchorGuestReadbackExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical Coordinates LevelDivision.Code LevelDivision BigOperators Cardinal
open Function Set MeasureTheory Cardinal Coordinates SuccessiveRoots KunenBorel LevelDivision LevelDivision.Code
open IU.Root.Ch17.JointGroups
noncomputable section

theorem fixed_multiple_torsion_stratum {K D : Type} [AddCommGroup D] [MeasurableSpace D]
    [StandardBorelSpace D] (hk : ℵ₀ ≤ #K) (hkc : #K ≤ Cardinal.continuum) (hK : Kunen K)
    (ha : Measurable (fun z : D×D => z.1+z.2)) (hs : Measurable (fun z : ℤ×D => z.1 • z.2))
    {n : ℕ} (β : Fin (n+1) → Bool) {s t : Fin (n+1)}
    (hst : s ≠ t) (hβs : β s = true) (hβt : β t = true) :
    ∃ g : MultilinearMap ℤ (fun i => AxisHost (β i)) D, Measurable g ∧
      (∀ x m, 0 < m → (∀ i, (actualAxisRecords (β i)).order (x i) ∣ m) →
        m • g x = 0) ∧
      (∀ x m, 0 < m → (∀ i, (actualAxisRecords (β i)).order (x i) ∣ m) →
        ∀ i, (actualAxisRecords (β i)).trunc m (x i) = 0 → g x = 0) ∧
      (∀ (A : Fin (n+1) → Type) [∀ i, AddCommGroup (A i)],
        (∀ i, #(A i) ≤ #K) →
        (∀ i, β i=true → IsTorsionPositive (A i)) →
        (∀ i, β i=false → TorsionFreeByPositive (A i)) →
        ∀ f : MultilinearMap ℤ A D, ∃ e : ∀ i, A i →+ AxisHost (β i),
          ∀ x, g (fun i => e i (x i)) = f x) := by
  obtain ⟨F,G,hG,hGr,hU⟩ := fixed_two_torsion_completion hk hkc hK ha hs β hst hβs hβt
  have hWitness (i : Fin (n+1)) (hi : β i=true) :
      (actualAxisRecords (β i)).TorsionWitness := by
    rw [hi]
    exact actualAxisRecords_torsion
  refine ⟨G,hG,?_,?_,?_⟩
  · intro x m hm hmx
    rw [hGr x m hm hmx]
    let y (i : Fin (n+1)) := (actualAxisRecords (β i)).trunc m (x i)
    have hkill : m • y s = 0 := by
      obtain ⟨u,hu⟩ := hmx s
      rw [hu,mul_comm,mul_smul,hWitness s hβs m (x s) hm (hmx s),nsmul_zero]
    have hh := F.map_update_smul y s (m : ℤ) (y s)
    rw [update_eq_self,natCast_zsmul,hkill] at hh
    simpa only [natCast_zsmul] using hh.symm.trans (F.map_coord_zero s (update_self _ _ _))
  · intro x m hm hx i hz
    rw [hGr x m hm hx]
    exact F.map_coord_zero i hz
  · intro A _ hA hT hQ f
    let fr (i : Fin (n+1)) : CyclicGuestFrame (β i) (A i) (#K) := by
      cases h : β i
      · exact guestFrame_free hk (hA i) (hQ i h)
      · exact guestFrame_torsion hk (hA i) (hT i h)
    let X (i : Fin (n+1)) := (fr i).index
    let go (i : Fin (n+1)) (a : X i) := axisTagOrder (β i) ((fr i).tag a)
    let a (i : Fin (n+1)) := (fr i).source.toIntLinearMap
    let u (x : ∀ i, X i) : D := f (fun i => a i (multicyclicGenerator go x i))
    have hu (x : ∀ i, X i) (i : Fin (n+1)) : go i (x i) • u x = 0 := by
      let y (j : Fin (n+1)) := a j (multicyclicGenerator go x j)
      have hz := multicyclicGenerator_annihilated go x i
      have hz' : (go i (x i) : ℤ) • y i = 0 := by
        rw [← map_smul,hz,map_zero]
      have h := f.map_update_smul y i (go i (x i) : ℤ) (y i)
      rw [update_eq_self,hz',natCast_zsmul] at h
      exact h.symm.trans (f.map_coord_zero i (update_self _ _ _))
    obtain ⟨p,hp⟩ := hU X (fun i => (fr i).small) u (fun i => (fr i).tag) hu
    let b (i : Fin (n+1)) := (labelledCyclic (β i) (fr i).tag (p i)).toIntLinearMap
    have hGen (x : ∀ i, X i) :
        F (fun i => b i (multicyclicGenerator go x i)) = f (fun i => a i (multicyclicGenerator go x i)) := by
      have h (i : Fin (n+1)) :
          b i (multicyclicGenerator go x i) = multicyclicGenerator (fun i => axisLabelOrder (β i))
            (fun i => axisLabelPack (β i) ((fr i).tag (x i),p i (x i))) i :=
        labelledCyclic_generator (β i) (fr i).tag (p i) (x i)
      simp only [h]
      exact hp x
    let e (i : Fin (n+1)) := (fr i).toHost (p i)
    refine ⟨e,fun x => ?_⟩
    let z (i : Fin (n+1)) := e i (x i)
    let m := ∏ i, (fr i).order (x i) * (actualAxisRecords (β i)).order (z i)
    have hm : 0 < m := Finset.prod_pos (fun i _ => Nat.mul_pos ((fr i).order_pos _)
      ((actualAxisRecords (β i)).pos_order _))
    have hp₀ (i : Fin (n+1)) :
        (fr i).order (x i) * (actualAxisRecords (β i)).order (z i) ∣ m :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hg₀ (i : Fin (n+1)) : (fr i).order (x i) ∣ m :=
      (dvd_mul_right _ _).trans (hp₀ i)
    have hg₁ (i : Fin (n+1)) : (actualAxisRecords (β i)).order (z i) ∣ m :=
      (dvd_mul_left _ _).trans (hp₀ i)
    change G z = f x
    rw [hGr z m hm hg₁]
    let y (i : Fin (n+1)) := (actualAxisRecords (β i)).trunc m (z i)
    choose w hw hwa hwb using fun i => (fr i).rep (p i) m hm (x i) (hg₀ i) (hg₁ i)
    have hx (i : Fin (n+1)) (hi : β i=true) : m • x i = 0 := by
      obtain ⟨u,hu⟩ := hg₀ i
      rw [hu,mul_comm,mul_smul,(fr i).order_kills (x i) hi,nsmul_zero]
    have hy (i : Fin (n+1)) (hi : β i=true) : m • y i = 0 := by
      have h := hWitness i hi m (z i) hm (hg₁ i)
      obtain ⟨u,hu⟩ := hg₁ i
      rw [hu,mul_comm,mul_smul,h,nsmul_zero]
    exact two_anchor_cyclic_guest_readback go f F a b hGen hst m x y
      ⟨hx s hβs,hx t hβt⟩ ⟨hy s hβs,hy t hβt⟩ w ⟨hw s hβs,hw t hβt⟩ hwa hwb

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.fixed_multiple_torsion_stratum
