import CohenPreservation1645

/-! §16.4.5. Read the actual Cohen rows as W-names for subsets of ω.
Count all possible names by their Boolean membership coefficients,
then exclude every shorter named enumeration by the separated rows. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal Set IU1631 IU1637Cohen EastonGround EastonBV EastonBV.Name
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]

theorem realMem (f : Color.{u} ℵ₀ → B) (n : Color.{u} ℵ₀) :
    mem (check (ordLabel (ord.{u} ℵ₀) n)) (realName f) = f n := by
  classical
  change (⨆ i : Color.{u} ℵ₀, f i ⊓ beq (check (ordLabel (ord.{u} ℵ₀) n))
    (check (ordLabel (ord.{u} ℵ₀) i))) = f n
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rcases eq_or_ne n i with rfl | hn
    · exact inf_le_left
    · rw [check_beq,ite_eq_right (fun he => hn (ordLabel_inj _ _ _ he)),inf_bot_eq]
      exact bot_le
  · exact le_iSup_of_le n (by rw [beq_refl,inf_top_eq])

theorem realSubset (f : Color.{u} ℵ₀ → B) :
    sub (realName f) (check (ordPreset (ord.{u} ℵ₀))) = ⊤ := by
  refine top_unique (le_iInf fun i => le_himp_iff.mpr ?_)
  exact le_top.trans_eq (checkedRoster_mem_at (ord.{u} ℵ₀) i).symm

private theorem realNormalize (x : Name B) :
    sub x (check (ordPreset (ord.{u} ℵ₀))) ≤ beq x
      (realName (fun i => mem (check (ordLabel (ord.{u} ℵ₀) i)) x)) := by
  have h := normalize_check_subset (B := B) (x := x) (ordPreset (ord.{u} ℵ₀)) le_rfl
  rw [check_ordPreset] at h
  simpa only [realName,indicator,idx,item,check_ordPreset] using h

private theorem freeDigit (p : Add κ) :
    ∃ n : Color.{u} ℵ₀, ∀ i : Color κ, (i,n) ∉ dom p := by
  by_contra! hn
  choose i hi using hn
  let f (n : Color.{u} ℵ₀) : dom p := ⟨(i n,n),hi n⟩
  have hf : Function.Injective f := fun _ _ e => congrArg (fun z : dom p => z.val.2) e
  exact (mk_ord_toType ℵ₀).not_lt ((mk_le_of_injective hf).trans_lt p.small)

theorem cohenDistinct (i j : Color κ) (hne : i ≠ j) :
    beq (cohenReal i) (cohenReal j) = ⊥ := by
  by_contra h
  obtain ⟨p,hp⟩ := addCondition h
  obtain ⟨n,hn⟩ := freeDigit p
  let q := put le_rfl p (i,n) (hn i) true
  have he : condition q ≤ sub (cohenReal i) (cohenReal j) :=
    (condition_mono (put_le le_rfl p (i,n) (hn i) true)).trans
      (hp.trans (by rw [beq_iff]; exact inf_le_left))
  have hm : condition q ≤ mem (check (ordLabel (ord.{u} ℵ₀) n)) (cohenReal i) := by
    rw [cohenReal,realMem]
    exact bit_true (put_bit le_rfl p (i,n) (hn i) true)
  have hq := (le_inf le_rfl hm).trans (mem_congr_set he)
  rw [cohenReal,realMem] at hq
  have hv := (bit_true_iff le_rfl q (j,n)).mp hq
  rcases mem_insert_iff.mp hv with hw|hw
  · exact hne (congrArg (fun z : (Color κ × Color.{u} ℵ₀) × Bool => z.1.1) hw.symm)
  · exact hn j (mem_dom.mpr ⟨true,hw⟩)

theorem cohenFresh (i : Color κ) (x : PSet.{u}) :
    beq (cohenReal i) (check x) = ⊥ := by
  classical
  by_contra h
  obtain ⟨p,hp⟩ := addCondition h
  obtain ⟨n,hn⟩ := freeDigit p
  rw [beq_iff] at hp
  have hm := mem_congr_set (z := check (ordLabel (ord.{u} ℵ₀) n)) (hp.trans inf_le_left)
  have ht := mem_congr_set (z := check (ordLabel (ord.{u} ℵ₀) n)) (hp.trans inf_le_right)
  rw [cohenReal,realMem,check_mem_exact] at hm ht
  apply hn i
  by_cases he : ordLabel (ord.{u} ℵ₀) n ∈ x
  · rw [ite_eq_left he,inf_top_eq] at ht
    exact mem_dom.mpr ⟨true,(bit_true_iff le_rfl p (i,n)).mp ht⟩
  · rw [ite_eq_right he] at hm
    exact mem_dom.mpr ⟨false,(bit_false_iff le_rfl p (i,n)).mp
      (le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr hm))⟩

/-- Named power set of ω with an actual graph witnessing its size bound. -/
theorem powerUpper (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) (hs : #B ≤ κ) :
    ∃ M : Name B, (∀ x : Name B, mem x M = sub x (check (ordPreset (ord.{u} ℵ₀)))) ∧
      IU1632.Raw.smallValue M κ = ⊤ := by
  classical
  have h : #(Color.{u} ℵ₀ → B) ≤ #(Color κ) := by
    simp only [mk_arrow,Color,Cardinal.lift_id,mk_ord_toType]
    exact (power_le_power_right hs).trans_eq hp
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
  let f (i : Color κ) := realName (Function.invFun e i)
  refine ⟨namedFamilyValues f,fun x => ?_,range_small f (zeroColor hκ)⟩
  rw [range_mem]
  apply le_antisymm
  · refine iSup_le fun i => ?_
    have hi := realSubset (Function.invFun e i)
    have he : beq x (f i) ≤ sub x (f i) := by rw [beq_iff]; exact inf_le_left
    refine le_iInf fun j => le_himp_iff.mpr ?_
    exact (le_inf (le_top.trans_eq hi.symm) (sub_apply he j)).trans (mem_congr_set le_rfl)
  · let g (i : Color.{u} ℵ₀) := mem (check (ordLabel (ord.{u} ℵ₀) i)) x
    apply le_iSup_of_le (e g)
    unfold f
    rw [Function.leftInverse_invFun e.injective g]
    exact realNormalize x

theorem powerLower {M : Name (CohenBA κ)}
    (hM : ∀ i : Color κ, mem (cohenReal i) M = ⊤)
    (μ : Cardinal.{u}) (hμ : μ < κ) : IU1632.Raw.smallValue M μ = ⊥ := by
  by_contra h
  obtain ⟨e,_,hc⟩ := IU1632.Raw.enumerate (bot_lt_iff_ne_bot.mpr h) le_rfl
  let f (j : Color μ) (i : Color κ) := beq (cohenReal i) (e j)
  have hd (j : Color μ) (i k : Color κ) (hne : i ≠ k) : Disjoint (f j i) (f j k) := by
    unfold f
    rw [disjoint_iff_inf_le,beq_symm (cohenReal k) (e j)]
    exact (beq_trans _ _ _).trans_eq (cohenDistinct i k hne)
  obtain ⟨p,hp⟩ := addCondition h
  obtain ⟨q,hq,S,hS,hs⟩ := addSupport p f hd
  have ht (i : Color κ) : i ∈ S := by
    have hv := hc (cohenReal i)
    rw [hM,inf_top_eq] at hv
    obtain ⟨r,hr,j,hj⟩ := condition_choose (((condition_mono hq).trans hp).trans hv)
    exact hs r hr j i hj
  have hk : #(Color κ) ≤ #S :=
    mk_le_of_injective (f := fun i : Color κ => (⟨i,ht i⟩ : S))
      (fun _ _ he => congrArg Subtype.val he)
  exact hμ.not_ge ((mk_ord_toType κ).symm.trans_le (hk.trans (hS.trans_eq (mk_ord_toType μ))))

theorem addContinuum (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) : Continuum κ := by
  obtain ⟨M,hM,hs⟩ := powerUpper hκ hp (addTransfer hκ hp).size
  exact ⟨⟨M,hM,hs,powerLower (fun i => (hM (cohenReal i)).trans (realSubset _))⟩,
    fun _ => realSubset _,cohenDistinct,cohenFresh⟩

theorem cohenFacts (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) : CohenFacts κ :=
  ⟨addCCC κ,addSize hκ,addTransfer hκ hp,addCardinals κ,addCofinalities κ,addContinuum hκ hp⟩

end IU1645
end

#print axioms IU1645.cohenDistinct
#print axioms IU1645.cohenFresh
#print axioms IU1645.powerUpper
#print axioms IU1645.powerLower
#print axioms IU1645.addContinuum
#print axioms IU1645.cohenFacts
