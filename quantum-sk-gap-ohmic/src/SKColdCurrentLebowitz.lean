module
public import SKColdCurrentJointProduct
public import SKColdNormalizedLatticeCover
public import SKColdCurrentBoundaryDeletion

@[expose] public section
noncomputable section
open Finset
open scoped ENNReal Classical BigOperators
namespace SKCold.Current

variable {E V : Type} [Fintype E] [Fintype V]

/-- The connected component of c has an even number of sources. Consequently
for an actual four-source coloring c is connected to at least one other
marked site. The argument also permits coincident marked sites. -/
theorem fourSource_connected (src dst : E → V) (q : E → Parity)
    (a b c d : V) (h : parity src dst q=endpointParity a b+endpointParity c d) :
    Nonempty (CopyWalk src dst c a) ∨ Nonempty (CopyWalk src dst c b) ∨
      Nonempty (CopyWalk src dst c d) := by
  by_cases ha : Nonempty (CopyWalk src dst c a)
  · exact Or.inl ha
  by_cases hb : Nonempty (CopyWalk src dst c b)
  · exact Or.inr (Or.inl hb)
  by_cases hd : Nonempty (CopyWalk src dst c d)
  · exact Or.inr (Or.inr hd)
  exfalso
  let s : Finset V := univ.filter fun x => Nonempty (CopyWalk src dst c x)
  have hmem (x : V) : x∈s ↔ Nonempty (CopyWalk src dst c x) := by simp [s]
  have hc : c∈s := (hmem c).mpr ⟨CopyWalk.nil c⟩
  have hcross (e : E) : ¬crosses s (src e) (dst e) := by
    intro hz
    rcases hz with h1|h1
    · obtain ⟨p⟩ := (hmem _).mp h1.1
      exact h1.2 ((hmem _).mpr ⟨p.append (.step e (Or.inl ⟨rfl,rfl⟩) (.nil _))⟩)
    · obtain ⟨p⟩ := (hmem _).mp h1.1
      exact h1.2 ((hmem _).mpr ⟨p.append (.step e (Or.inr ⟨rfl,rfl⟩) (.nil _))⟩)
  have hs := parity_cut s src dst q
  rw [h] at hs
  simp only [Pi.add_apply,Finset.sum_add_distrib,cut_endpoints,hcross,if_false,
    Finset.sum_const_zero] at hs
  have hab : ¬crosses s a b := by
    simp [crosses,(hmem a).not.mpr ha,(hmem b).not.mpr hb]
  have hcd : crosses s c d := Or.inl ⟨hc,(hmem d).not.mpr hd⟩
  rw [if_neg hab,if_pos hcd,zero_add] at hs
  exact one_ne_zero hs

omit [Fintype V] in
private theorem pair_recombine (a b c d : V) :
    endpointParity a b+endpointParity c d+endpointParity c a=endpointParity b d := by
  funext x
  change (siteParity a x+siteParity b x)+(siteParity c x+siteParity d x)+
    (siteParity c x+siteParity a x)=siteParity b x+siteParity d x
  calc
    _ = (siteParity a x+siteParity a x)+(siteParity c x+siteParity c x)+
       (siteParity b x+siteParity d x) := by abel
    _ = _ := by rw [addSelf,addSelf,zero_add,zero_add]

omit [Fintype V] in
private theorem pair_recombine' (a b c d : V) :
    endpointParity a b+endpointParity c d+endpointParity c b=endpointParity a d := by
  have hs : endpointParity b a=endpointParity a b := by
    unfold endpointParity
    exact add_comm _ _
  rw [←hs]
  exact pair_recombine b a c d

private theorem fourCount_bound (src dst : E → V) (cap : E → ℕ) (a b c d : V) :
    Nat.card (sameGraphSectors src dst cap (endpointParity a b+endpointParity c d) 0) ≤
      Nat.card (sameGraphSectors src dst cap (endpointParity a b) (endpointParity c d)) +
      Nat.card (sameGraphSectors src dst cap (endpointParity b d) (endpointParity c a)) +
      Nat.card (sameGraphSectors src dst cap (endpointParity a d) (endpointParity c b)) := by
  let C := sameGraphSectors src dst cap (endpointParity a b+endpointParity c d) 0
  have hS {u v : V} (p : CopyWalk (src ∘ Sigma.fst : Copies cap → V) (dst ∘ Sigma.fst) u v) :
      Nat.card C=Nat.card (sameGraphSectors src dst cap
        (endpointParity a b+endpointParity c d+endpointParity u v) (endpointParity u v)) := by
    simpa only [C,sameGraphSectors,id_eq,zero_add] using
      (source_card_eq id p (endpointParity a b+endpointParity c d) 0)
  by_cases hcd : Nonempty (CopyWalk (src ∘ Sigma.fst : Copies cap → V) (dst ∘ Sigma.fst) c d)
  · have h0 : endpointParity c d+endpointParity c d=0 := funext fun _ => addSelf _
    have hh := hS hcd.some
    rw [add_assoc,h0,add_zero] at hh
    change Nat.card C≤_
    omega
  · by_cases hC : Nonempty C
    · obtain ⟨q⟩ := hC
      have hq := q.property.1
      rcases fourSource_connected _ _ q.val a b c d hq with ha|hb|hf
      · have hh := hS ha.some
        rw [pair_recombine] at hh
        change Nat.card C≤_
        omega
      · have hh := hS hb.some
        rw [pair_recombine'] at hh
        change Nat.card C≤_
        omega
      · exact False.elim (hcd hf)
    · have hC0 : Nat.card C=0 := by
        let _ : IsEmpty C := ⟨fun u => hC ⟨u⟩⟩
        exact Nat.card_of_isEmpty
      change Nat.card C≤_
      rw [hC0]
      exact Nat.zero_le _

/-- Original zero-field random-current Lebowitz inequality before
normalization. No same-graph coupling, parity, or repeated-site hypotheses
are inserted at the spin stage. -/
theorem jointLebowitz (J : E → ℝ≥0∞) (src dst : E → V) (a b c d : V) :
    jointSectorWeight J src dst (endpointParity a b+endpointParity c d) 0 ≤
      jointSectorWeight J src dst (endpointParity a b) (endpointParity c d) +
      jointSectorWeight J src dst (endpointParity b d) (endpointParity c a) +
      jointSectorWeight J src dst (endpointParity a d) (endpointParity c b) := by
  unfold jointSectorWeight
  rw [←ENNReal.tsum_add,←ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro cap
  rw [←add_mul,←add_mul,←Nat.cast_add,←Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast fourCount_bound src dst cap a b c d) zero_le

/-- Lebowitz for the actual normalized finite Ising Gibbs functions, at full
original nonnegative labeled interactions. The remaining analytic step is
positive comparison along the physical retarded interpolation. -/
theorem originalSpin_Lebowitz (src dst : E → V) {J : E → ℝ} (hJ : ∀ e,0≤J e)
    (a b c d : V) :
    spinExpect (bondAction src dst J) (endpointParity a b+endpointParity c d) ≤
      spinExpect (bondAction src dst J) (endpointParity a b) *
        spinExpect (bondAction src dst J) (endpointParity c d) +
      spinExpect (bondAction src dst J) (endpointParity b d) *
        spinExpect (bondAction src dst J) (endpointParity c a) +
      spinExpect (bondAction src dst J) (endpointParity a d) *
        spinExpect (bondAction src dst J) (endpointParity c b) := by
  let A := endpointParity a b
  let B := endpointParity c d
  let U := endpointParity b d
  let V₀ := endpointParity c a
  let X := endpointParity a d
  let Y := endpointParity c b
  let H := bondAction src dst J
  let Z := spinPartition H 0
  let N : ℝ := Fintype.card (V → Parity)
  let k : ℝ := N*N
  let L := spinPartition H (A+B)*Z
  let R₁ := spinPartition H A*spinPartition H B
  let R₂ := spinPartition H U*spinPartition H V₀
  let R₃ := spinPartition H X*spinPartition H Y
  have hn : 0<N := by unfold N; positivity
  have hz : 0<Z := spinPartition_empty_pos H
  have hk : 0<k := mul_pos hn hn
  have hP := originalSpinPartition_nonneg src dst hJ
  have hE (S T : V → Parity) :
      singleSectorWeight src dst J S * singleSectorWeight src dst J T =
        ENNReal.ofReal (spinPartition H S * spinPartition H T/k) := by
    rw [singleSector_eq_spinPartition src dst hJ,singleSector_eq_spinPartition src dst hJ]
    change ENNReal.ofReal (spinPartition H S/N)*ENNReal.ofReal (spinPartition H T/N)=_
    rw [←ENNReal.ofReal_mul (div_nonneg (hP S) hn.le),div_mul_div_comm]
  have h := jointLebowitz (ENNReal.ofReal ∘ J) src dst a b c d
  change jointSectorWeight (ENNReal.ofReal ∘ J) src dst (A+B) 0 ≤
    jointSectorWeight (ENNReal.ofReal ∘ J) src dst A B +
    jointSectorWeight (ENNReal.ofReal ∘ J) src dst U V₀ +
    jointSectorWeight (ENNReal.ofReal ∘ J) src dst X Y at h
  simp only [jointSectorWeight_eq_product src dst hJ,hE] at h
  change ENNReal.ofReal (L/k)≤ENNReal.ofReal (R₁/k)+ENNReal.ofReal (R₂/k)+
    ENNReal.ofReal (R₃/k) at h
  have h₁ : 0≤R₁/k := div_nonneg (mul_nonneg (hP A) (hP B)) hk.le
  have h₂ : 0≤R₂/k := div_nonneg (mul_nonneg (hP U) (hP V₀)) hk.le
  have h₃ : 0≤R₃/k := div_nonneg (mul_nonneg (hP X) (hP Y)) hk.le
  rw [←ENNReal.ofReal_add h₁ h₂,←ENNReal.ofReal_add (add_nonneg h₁ h₂) h₃] at h
  have hr := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg h₁ h₂) h₃)).mp h
  have hp : L≤R₁+R₂+R₃ := (div_le_div_iff_of_pos_right hk).mp (by
    simpa only [add_div] using hr)
  have hp' := div_le_div_of_nonneg_right hp (mul_nonneg hz.le hz.le)
  have hL : L/(Z*Z)=spinPartition H (A+B)/Z := by
    dsimp [L]
    field_simp
  rw [hL,add_div,add_div] at hp'
  simpa only [R₁,R₂,R₃,←div_mul_div_comm,spinExpect,H,Z,A,B,U,V₀,X,Y] using hp'

end SKCold.Current
end
#print axioms SKCold.Current.fourSource_connected
#print axioms SKCold.Current.jointLebowitz

#print axioms SKCold.Current.originalSpin_Lebowitz
