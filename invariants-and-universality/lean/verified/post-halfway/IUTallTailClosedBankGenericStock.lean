import IUClosedBankLocalWindowStock
import IUTallTailPrefixesStock
import IUMarkedSingletonBandDichotomyStock

namespace InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity
open Set Filter Function Topology TopologicalSpace MeasureTheory
open Submeasure
open scoped Classical Topology
noncomputable section
universe u

theorem tall_mass_eventually_small (M : ExhaustionMass) {S : Set ℕ}
    (hS : SingletonTailSmall M S) (ε : ℝ) (hε : 0<ε) :
    ∃ n : ℕ,∀ i ∈ S, n ≤ i → M.mass {i} < ε := by
  obtain ⟨K,hK⟩ := (hS ε hε).bddAbove
  refine ⟨K+1,fun i hi hki=>lt_of_not_ge (fun e=>?_ )⟩
  have he := hK ⟨hi,e⟩
  omega

variable {Y : Type u} [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
variable {M : ExhaustionMass} {S : Set ℕ}

theorem tall_tail_closed_bank_generic (hS : SingletonTailSmall M S) (E : ℕ→Setoid Y)
    (hE : ∀ n,IsClosed {p : Y×Y | E n p.1 p.2}) (hUp : Monotone E)
    (f : TailBits S→Y) (mf : Measurable f)
    (hOrbit : ∀ (g : TailGroup M) x,∃ n,E n (f x) (f (g • x))) :
    ∃ w : TailBits S,{x | ∃ n,E n (f w) (f x)}∈residual _ := by
  let : PolishSpace Bool := PolishSpace.mk
  let : MeasurableSpace (TailGroup M) := borel _
  let : BorelSpace (TailGroup M) := ⟨rfl⟩
  obtain ⟨V,W,C,n,oV,nV,_hV,oW,hW,rC,cC,hWindow⟩ :=
    closed_bank_local_window E hE mf hOrbit isOpen_univ ⟨fun _=>false,trivial⟩
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (oW.mem_nhds hW)
  obtain ⟨k,hk⟩ := tall_mass_eventually_small M hS ε hε
  obtain ⟨c,hc⟩ := nV
  obtain ⟨l,hl⟩ := exists_tailPrefix_subset c oV hc
  let N := max k l
  let U := tailPrefix c N
  have UL : U⊆V := fun _ hx=>hl (fun i hi=>hx i (hi.trans_le (le_max_right _ _)))
  have nU : U.Nonempty := ⟨c,tailPrefix_self c N⟩
  have oU : IsOpen U := tailPrefix_isOpen c N
  obtain ⟨D,rD,DC,hD⟩ := residual_flipWord_core M rC
  obtain ⟨w,hwU,hwD⟩ := (dense_of_mem_residual rD).inter_open_nonempty U oU nU
  have hLocal (x y : TailBits S) (hx : x∈U) (hy : y∈U) (hxD : x∈D) (hyD : y∈D) :
      E n (f x) (f y) := by
    have hAt (m : ℕ) : bitPatch x y m∈U := by
      intro i hi
      by_cases h : i.val<m
      · exact (ite_eq_left h).trans (hy i hi)
      · exact (ite_eq_right h).trans (hx i hi)
    have hDin (m : ℕ) : bitPatch x y m∈D := by
      obtain ⟨L,hL⟩ := bitPatch_is_flipWord M x y m
      rw [hL]
      exact hD L x hxD
    have hChain : ∀ j : ℕ,E n (f x) (f (bitPatch x y (N+j))) := by
      intro j
      induction j with
      | zero =>
        have hh : bitPatch x y N=x := by
          funext i
          change (if i.val<N then y i else x i)=x i
          by_cases e : i.val<N
          · rw [ite_eq_left e,hy i e,hx i e]
          · exact ite_eq_right e
        simpa only [Nat.add_zero,hh] using (E n).refl (f x)
      | succ j ih =>
        change E n (f x) (f (bitPatch x y ((N+j)+1)))
        rcases bitPatch_step M x y (N+j) with e|⟨hj,e⟩
        · rwa [e]
        · rw [e]
          apply (E n).trans ih
          have hsmall : singletonFlip M (N+j)∈W := by
            apply hBall
            change dist (singletonFlip M (N+j)) 1<ε
            rw [singletonFlip_dist_one]
            exact hk (N+j) hj ((le_max_left _ _).trans (Nat.le_add_right _ _))
          exact hWindow (bitPatch x y (N+j)) _ (UL (hAt _)) hsmall (DC (hDin _)) (e ▸ DC (hDin _))
    have hN : Tendsto (fun j : ℕ=>N+j) atTop atTop :=
      tendsto_atTop_mono (fun j=>show j≤N+j by omega) tendsto_id
    have hT : Tendsto (fun j=>bitPatch x y (N+j)) atTop (𝓝[C] y) :=
      tendsto_nhdsWithin_iff.mpr ⟨(bitPatch_tendsto x y).comp hN,Eventually.of_forall (fun j=>DC (hDin (N+j)))⟩
    have hfT : Tendsto (fun j=>f (bitPatch x y (N+j))) atTop (𝓝 (f y)) :=
      (show Tendsto f (𝓝[C] y) (𝓝 (f y)) from cC y (DC hyD)).comp hT
    exact (hE n).mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hfT) (Eventually.of_forall hChain)
  refine ⟨w,mem_of_superset rD (fun x hx=>?_ )⟩
  obtain ⟨L,hL⟩ := bitPatch_is_flipWord M x c N
  have hCU : flipWord M L • x∈U := hL ▸ bitPatch_mem_tailPrefix x c N
  obtain ⟨j,hj⟩ := hOrbit (flipWord M L) x
  have hh := hLocal w (flipWord M L • x) hwU hCU hwD (hD L x hx)
  refine ⟨max j n,(E (max j n)).trans (hUp (le_max_right _ _) hh)
    ((E (max j n)).symm (hUp (le_max_left _ _) hj))⟩

end
end InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity

#print axioms InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity.tall_tail_closed_bank_generic
