import IUMarkedSoleckiDyadicStock
import IUMarkedSoleckiRecoveryStock

namespace InvariantsUniversality.MarkedFreeze.Solecki
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped Classical Topology ENNReal
noncomputable section

variable {I : BorelNatIdeal} (D : DyadicBank I)

def WeightedCover (S : Set ℕ) := {L : List (Token D) // S⊆support (coverWord D L)}

def infCover (S : Set ℕ) : ℝ≥0∞ :=
  ⨅ c : WeightedCover D S, ENNReal.ofReal (coverCost D c.val)

theorem infCover_le_of_cover {S : Set ℕ} {L : List (Token D)}
    (h : S⊆support (coverWord D L)) :
    infCover D S ≤ ENNReal.ofReal (coverCost D L) :=
  iInf_le (fun c : WeightedCover D S=>ENNReal.ofReal (coverCost D c.val)) ⟨L,h⟩

theorem infCover_empty : infCover D ∅ = 0 :=
  bot_unique ((infCover_le_of_cover D (L:=[]) (empty_subset _)).trans_eq (by simp))

theorem infCover_mono {S T : Set ℕ} (h : S⊆T) : infCover D S ≤ infCover D T :=
  le_iInf fun c=>infCover_le_of_cover D (h.trans c.property)

theorem infCover_union (S T : Set ℕ) : infCover D (S∪T) ≤ infCover D S+infCover D T := by
  unfold infCover
  rw [ENNReal.iInf_add]
  refine le_iInf fun c=>?_ 
  rw [ENNReal.add_iInf]
  refine le_iInf fun d=>?_ 
  have hc : S∪T⊆support (coverWord D (c.val++d.val)) := by
    rw [coverWord_append,support_bitJoin]
    exact union_subset_union c.property d.property
  exact (infCover_le_of_cover D hc).trans_eq (by rw [coverCost_append,
    ENNReal.ofReal_add (coverCost_nonneg D _) (coverCost_nonneg D _)])

theorem infCover_one {S : Set ℕ} {x : Cantor} (n : ℕ) (h : x∈D.cells n) (hS : S⊆support x) :
    infCover D S ≤ ENNReal.ofReal (dyadic n) := by
  let t : Token D := ⟨n,x,h⟩
  have he : support (coverWord D [t])=support x := by
    rw [show coverWord D [t]=bitJoin t.word (fun _=>false) by rfl, support_bitJoin]
    simp [support,t]
  have hc := infCover_le_of_cover D (he.symm ▸ hS)
  simpa [Token.weight,t] using hc

theorem infCover_lt_forces {S : Set ℕ} {n : ℕ} (h : infCover D S < ENNReal.ofReal (dyadic n)) :
    encodeSet S∈D.cells n := by
  obtain ⟨c,hc⟩ := iInf_lt_iff.mp h
  have hh := (ENNReal.ofReal_lt_ofReal_iff (dyadic_pos n)).mp hc
  exact (D.big n).2.1 (by simpa only [support_encodeSet] using c.property) (tiny_cover_in_bank D n c.val hh)

def bankMass : Submeasure.RawSubmeasure where
  mass S := ⨆ n : ℕ,infCover D (S∩Iio n)
  empty := by simp [infCover_empty]
  mono := fun {S T} h =>
    iSup_le fun n=>(infCover_mono D (inter_subset_inter_left (Iio n) h)).trans
      (le_iSup (fun m : ℕ=>infCover D (T∩Iio m)) n)
  subadd S T := by
    refine iSup_le fun n=>?_ 
    rw [union_inter_distrib_right]
    exact (infCover_union D _ _).trans (add_le_add (le_iSup (fun m : ℕ=>infCover D (S∩Iio m)) n)
      (le_iSup (fun m : ℕ=>infCover D (T∩Iio m)) n))
  lower S c h := by
    refine iSup_le fun n=>?_
    have hn := (le_iSup (fun m : ℕ=>infCover D ((S∩Iio n)∩Iio m)) n).trans (h n)
    simpa only [inter_assoc,inter_self] using hn

theorem infCover_le_bankMass (S : Set ℕ) (n : ℕ) :
    infCover D (S∩Iio n) ≤ (bankMass D).mass S := le_iSup (fun m : ℕ=>infCover D (S∩Iio m)) n

theorem bankMass_finite (S : Set ℕ) : (bankMass D).mass S ≤ 1 := by
  apply iSup_le
  intro n
  have h := infCover_one D (S:=S∩Iio n) 0 (x:=encodeSet S)
    (by rw [D.zero]; exact mem_univ _) (by simp only [support_encodeSet]; exact inter_subset_left)
  simpa [dyadic] using h

theorem encode_trunc_tendsto (S : Set ℕ) :
    Tendsto (fun n : ℕ=>encodeSet (S∩Iio n)) atTop (𝓝 (encodeSet S)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  simp [encodeSet,Nat.lt_of_succ_le hn]

theorem bankMass_exact_exh (S : Set ℕ) : I.small S ↔ (bankMass D).Exh S := by
  constructor
  · intro h ε hε
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (show (1/2:ℝ)<1 by norm_num)
    obtain ⟨m,hm⟩ := (D.big n).2.2 S h
    refine ⟨m,?_⟩
    have hle : (bankMass D).mass (S∩Ici m) ≤ ENNReal.ofReal (dyadic n) := by
      apply iSup_le
      intro l
      exact infCover_one D n hm (by rw [support_encodeSet]; exact inter_subset_left)
    exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hn)
  · intro h
    apply (ideal_iff_all_big_tails I S).mpr
    intro K hK
    obtain ⟨n,hn⟩ := D.cofinal K hK
    obtain ⟨m,hm⟩ := h (dyadic n) (dyadic_pos n)
    have hC (l : ℕ) : encodeSet ((S∩Ici m)∩Iio l)∈D.cells n :=
      infCover_lt_forces D ((infCover_le_bankMass D (S∩Ici m) l).trans_lt hm)
    exact ⟨m,hn ((D.big n).1.isClosed.mem_of_tendsto (encode_trunc_tendsto (S∩Ici m))
      (Eventually.of_forall hC))⟩

theorem rawExhaustion_of_noRK (I : BorelNatIdeal) (hI : NoRK I) :
    ∃ M : Submeasure.RawSubmeasure,
      M.mass univ ≤ 1 ∧ ∀ S : Set ℕ,I.small S ↔ M.Exh S := by
  obtain ⟨D⟩ := exists_dyadicBank I hI
  exact ⟨bankMass D,bankMass_finite D _,bankMass_exact_exh D⟩

theorem rawExhaustion_of_pIdeal (I : BorelNatIdeal) (hI : PIdeal I) :
    ∃ M : Submeasure.RawSubmeasure,
      M.mass univ ≤ 1 ∧ ∀ S : Set ℕ,I.small S ↔ M.Exh S :=
  rawExhaustion_of_noRK I (fun ⟨_r,hr⟩=>rkRowMap_not_pIdeal I hr hI)

end
end InvariantsUniversality.MarkedFreeze.Solecki

#print axioms InvariantsUniversality.MarkedFreeze.Solecki.bankMass_exact_exh
#print axioms InvariantsUniversality.MarkedFreeze.Solecki.rawExhaustion_of_pIdeal
