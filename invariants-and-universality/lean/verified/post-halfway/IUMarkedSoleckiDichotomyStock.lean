import IUMarkedSoleckiMassStock

namespace InvariantsUniversality.MarkedFreeze.Solecki
open Set Filter Function
open scoped Classical ENNReal BigOperators
noncomputable section

def firstSets (S : ℕ→Set ℕ) (n : ℕ) := ⋃ i<n,S i

theorem firstSets_zero (S : ℕ→Set ℕ) : firstSets S 0 = ∅ := by
  simp [firstSets]

theorem firstSets_succ (S : ℕ→Set ℕ) (n : ℕ) :
    firstSets S (n+1) = firstSets S n ∪ S n := by
  ext x
  simp only [firstSets,mem_iUnion,Set.mem_union]
  constructor
  · rintro ⟨i,hi,hxi⟩
    rcases (Nat.lt_succ_iff_lt_or_eq.mp hi) with hi|rfl
    · exact Or.inl ⟨i,hi,hxi⟩
    · exact Or.inr hxi
  · rintro (⟨i,hi,hxi⟩|hxi)
    · exact ⟨i,hi.trans (Nat.lt_succ_self _),hxi⟩
    · exact ⟨n,Nat.lt_succ_self n,hxi⟩

theorem finite_subset_firstSets (S : ℕ→Set ℕ) (F : Set ℕ)
    (hF : F.Finite) (h : F ⊆ ⋃ i,S i) : ∃ n, F ⊆ firstSets S n := by
  have pick (x : F) : ∃ i, x.val∈S i := by simpa only [mem_iUnion] using h x.property
  choose idx hidx using pick
  let : Finite F := hF.to_subtype
  obtain ⟨b,hb⟩ := (Set.finite_range idx).bddAbove
  refine ⟨b+1,fun x hx=>?_⟩
  have hi := hb (Set.mem_range_self (f:=idx) ⟨x,hx⟩)
  exact mem_iUnion.mpr ⟨idx ⟨x,hx⟩,mem_iUnion.mpr ⟨Nat.lt_succ_of_le hi,hidx _⟩⟩

theorem mass_firstSets (P : Submeasure.RawSubmeasure) (S : ℕ→Set ℕ) (n : ℕ) :
    P.mass (firstSets S n) ≤ ∑ i ∈ Finset.range n,P.mass (S i) := by
  induction n with
  | zero => simp [firstSets_zero,P.empty]
  | succ n ih =>
    rw [firstSets_succ,Finset.sum_range_succ]
    exact (P.subadd _ _).trans (add_le_add ih le_rfl)

theorem mass_iUnion (P : Submeasure.RawSubmeasure) (S : ℕ→Set ℕ) :
    P.mass (⋃ i,S i) ≤ ∑' i,P.mass (S i) := by
  apply P.lower
  intro m
  obtain ⟨n,hn⟩ := finite_subset_firstSets S _ ((finite_Iio m).subset inter_subset_right)
    inter_subset_left
  exact (P.mono hn).trans ((mass_firstSets P S n).trans (ENNReal.sum_le_tsum _))

theorem rawExh_union (P : Submeasure.RawSubmeasure) {S T : Set ℕ}
    (hS : P.Exh S) (hT : P.Exh T) : P.Exh (S∪T) := by
  intro ε hε
  have hhalf : 0<ε/2 := by positivity
  obtain ⟨m,hm⟩ := hS (ε/2) hhalf
  obtain ⟨n,hn⟩ := hT (ε/2) hhalf
  refine ⟨max m n,?_⟩
  rw [union_inter_distrib_right]
  have him := P.mono (inter_subset_inter_right S (Ici_subset_Ici.mpr (le_max_left m n)))
  have hin := P.mono (inter_subset_inter_right T (Ici_subset_Ici.mpr (le_max_right m n)))
  have hs := ENNReal.add_lt_add (him.trans_lt hm) (hin.trans_lt hn)
  rw [← ENNReal.ofReal_add hhalf.le hhalf.le,add_halves] at hs
  exact (P.subadd _ _).trans_lt hs

theorem rawExh_firstSets (P : Submeasure.RawSubmeasure) (S : ℕ→Set ℕ)
    (hS : ∀ n,P.Exh (S n)) (n : ℕ) : P.Exh (firstSets S n) := by
  induction n with
  | zero =>
    intro ε hε
    exact ⟨0,by simp [firstSets_zero,P.empty,ENNReal.ofReal_pos.mpr hε]⟩
  | succ n ih => rw [firstSets_succ]; exact rawExh_union P ih (hS n)

theorem dyadic_tsum_offset (N : ℕ) :
    (∑' i : ℕ,ENNReal.ofReal (dyadic (i+N+1))) = ENNReal.ofReal (dyadic N) := by
  simp only [dyadic,ENNReal.ofReal_pow (show 0≤(1/2:ℝ) by norm_num)]
  have he : ENNReal.ofReal (1/2:ℝ) = (2⁻¹ : ℝ≥0∞) := by
    rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num
  rw [he]
  have hN (i : ℕ) : (2⁻¹ : ℝ≥0∞)^(i+N+1)=(2⁻¹)^N*(2⁻¹)^(i+1) := by
    rw [show i+N+1=N+(i+1) by omega,pow_add]
  simp only [hN,ENNReal.tsum_mul_left,ENNReal.tsum_geometric_add_one]
  rw [ENNReal.one_sub_inv_two,inv_inv,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),mul_one]

theorem pIdeal_of_rawExhaustion (I : BorelNatIdeal) (P : Submeasure.RawSubmeasure)
    (hI : ∀ S : Set ℕ,I.small S ↔ P.Exh S) : PIdeal I := by
  intro S hS
  have hExh (n : ℕ) := (hI (S n)).mp (hS n)
  choose k hk using fun n=>hExh n (dyadic (n+1)) (dyadic_pos _)
  let τ (n : ℕ) := S n∩Ici (k n)
  let U : Set ℕ := ⋃ n,τ n
  refine ⟨U,(hI U).mpr ?_,?_⟩
  · intro ε hε
    have hhalf : 0<ε/2 := by positivity
    obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hhalf (show (1/2:ℝ)<1 by norm_num)
    obtain ⟨m,hm⟩ := rawExh_firstSets P S hExh N (ε/2) hhalf
    let V : Set ℕ := ⋃ i : ℕ,τ (i+N)
    have hV : P.mass V ≤ ENNReal.ofReal (dyadic N) :=
      (mass_iUnion P (fun i=>τ (i+N))).trans
        ((ENNReal.tsum_le_tsum fun i => (hk (i+N)).le).trans_eq (dyadic_tsum_offset N))
    have hsubset : U∩Ici m ⊆ (firstSets S N∩Ici m)∪V := by
      rintro x ⟨hx,hxm⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      by_cases hlt : i<N
      · exact Or.inl ⟨mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hlt,hi.1⟩⟩,hxm⟩
      · apply Or.inr
        exact mem_iUnion.mpr ⟨i-N,by rwa [Nat.sub_add_cancel (Nat.le_of_not_gt hlt)]⟩
    have hb : P.mass V < ENNReal.ofReal (ε/2) :=
      hV.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hhalf).mpr hN)
    have hh := ENNReal.add_lt_add hm hb
    rw [← ENNReal.ofReal_add hhalf.le hhalf.le, add_halves] at hh
    exact ⟨m,((P.mono hsubset).trans (P.subadd _ _)).trans_lt hh⟩
  · intro n
    refine (finite_Iio (k n)).subset fun x hx=>?_ 
    by_contra! h
    exact hx.2 (mem_iUnion.mpr ⟨n,⟨hx.1,Nat.le_of_not_gt h⟩⟩)

theorem exists_RK_of_not_pIdeal (I : BorelNatIdeal) (hI : ¬PIdeal I) :
    ∃ r : ℕ→ℕ×ℕ, ExhaustionRoster.RKRowMap I r := by
  by_contra! hn
  have hNo : NoRK I := fun ⟨_,hr⟩=>hn _ hr
  obtain ⟨P,_hP,hExact⟩ := rawExhaustion_of_noRK I hNo
  exact hI (pIdeal_of_rawExhaustion I P hExact)

end
end InvariantsUniversality.MarkedFreeze.Solecki

#print axioms InvariantsUniversality.MarkedFreeze.Solecki.pIdeal_of_rawExhaustion
#print axioms InvariantsUniversality.MarkedFreeze.Solecki.exists_RK_of_not_pIdeal
