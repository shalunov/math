module
public import SlabBase14
public import SlabWidth14

@[expose] public section
noncomputable section
open Set AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative.Slab
variable {K : Type*} [Field K] {n : ℕ}

def cubeSubsets (n M : ℕ) := (natBox n M).powerset

/-- Choose the single integer and all equations before a specialization or
    a coset is known. This includes the affine-span width margin, Hilbert
    growth of the actual excluded locus, and the strict sparse-factor threshold. -/
theorem prepare_slab (F E : LaurentRing K n) (hF : Irreducible F)
    (hE : ¬ F ∣ E) (hspan : FullQ (supportDirections F)) (start : ℕ) :
    ∃ M ≥ start, ∃ B : (cubeSubsets n M) → LaurentRing K n,
      (∀ j, B j ∈ badIdeal F E) ∧
      ∀ w : (Fin n → ℤ) →+ ℝ, weightMass w = 1 →
        ∃ j, B j ≠ 0 ∧ (B j).coeff.support ⊆ natBox n M ∧
          (F.coeff.support.card - 1 : ℕ)*directionalWidth w (B j) < directionalWidth w F := by
  classical
  obtain ⟨b,hb,hwF⟩ := uniform_width F hF.ne_zero hspan
  let N : ℕ := F.coeff.support.card - 1
  let ε : ℝ := b / ((N:ℝ)+1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have gap : (N:ℝ)*ε < b := by
    have he : ε*((N:ℝ)+1) = b := div_mul_cancel₀ _ (by positivity)
    nlinarith only [he,hε]
  obtain ⟨C,hC⟩ := exists_nat_ge (2/ε)
  have cε : (2:ℝ) ≤ C*ε := (div_le_iff₀ hε).mp hC
  obtain ⟨M₀,hM⟩ := bad_slab_count F E hF hE (C+1)
  let M := max start M₀
  let box := natBox n M
  let I := badIdeal F E
  let d := Module.finrank K (boxSpace I box)
  obtain ⟨v,hv⟩ := witnesses_before_directions I box
  let B (j : cubeSubsets n M) := if d < j.val.card then v j.val else 0
  have subbox (j : cubeSubsets n M) : j.val ⊆ box := Finset.mem_powerset.mp j.property
  refine ⟨M,le_max_left ..,B,fun j => ?_,fun w hw => ?_⟩
  · by_cases h : d < j.val.card
    · simpa [B,h] using (hv j.val (subbox j) h).1
    · simp [B,h]
  · have bounds (a : Fin n → ℤ) (ha : a ∈ box) :
        -(M:ℝ) ≤ w a ∧ w a ≤ -(M:ℝ)+(C*M:ℕ)*ε := by
      obtain ⟨lo,hi⟩ := abs_le.mp (box_abs_weight w hw ha)
      refine ⟨lo,hi.trans ?_⟩
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right cε (by positivity : (0:ℝ) ≤ M)]
    have count : (C*M+1)*d < box.card := by
      have h := hM M (le_max_right ..)
      exact (Nat.mul_le_mul_right d (by simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; omega : C*M+1 ≤ (C+1)*(M+1))).trans_lt h
    obtain ⟨J,hJ,hsize,t,ht⟩ := dense_slab box w (-M) ε hε (C*M) d bounds count
    let j : cubeSubsets n M := ⟨J,Finset.mem_powerset.mpr hJ⟩
    have ej : B j = v J := ite_eq_left hsize
    obtain ⟨_,hn,hs⟩ := hv J hJ hsize
    have hb' : directionalWidth w (v J) ≤ ε := by
      have h := width_of_interval w hn (fun a ha => ht a (hs ha))
      linarith
    refine ⟨j,ej ▸ hn,ej ▸ hs.trans hJ,?_⟩
    rw [ej]
    exact ((mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg N)).trans_lt gap).trans_le (hwF w hw)

theorem width_of_same_support {L : Type*} [Field L] (w : (Fin n → ℤ) →+ ℝ)
    {F : LaurentRing K n} {G : LaurentRing L n} (hf : F ≠ 0)
    (hs : G.coeff.support = F.coeff.support) : directionalWidth w G = directionalWidth w F := by
  have hg : G ≠ 0 := by
    obtain ⟨a,ha⟩ := support_ne hf
    intro e; rw [← hs,e] at ha; simp at ha
  have ht (v : (Fin n → ℤ) →+ ℝ) : topWeight v G = topWeight v F := by
    obtain ⟨a,ha,ea⟩ := attain_topWeight v hf
    obtain ⟨b,hb,eb⟩ := attain_topWeight v hg
    exact le_antisymm (eb ▸ le_topWeight v (hs ▸ hb)) (ea ▸ le_topWeight v (hs.symm ▸ ha))
  simp [directionalWidth,ht]

def diameter (S : Finset (Fin n → ℤ)) : ℕ :=
  S.sup (fun a => S.sup (fun b => Finset.univ.sup fun i => (a i-b i).natAbs))

theorem short_inj_support {r M : ℕ} (D : (Fin n → ℤ) →+ (Fin r → ℤ))
    (short : ∀ a : Fin n → ℤ, D a = 0 → (∀ i, |a i| ≤ (M:ℤ)) → a = 0)
    (S : Finset (Fin n → ℤ)) (hSM : diameter S ≤ M) : Set.InjOn D (↑S : Set (Fin n → ℤ)) := by
  intro a ha b hb h
  apply sub_eq_zero.mp
  apply short _ (by rw [map_sub,h,sub_self])
  intro i
  have bound : (a i - b i).natAbs ≤ diameter S :=
    (Finset.le_sup (f := fun j => (a j-b j).natAbs) (Finset.mem_univ i)).trans
      ((Finset.le_sup (f := fun b => Finset.univ.sup fun j => (a j-b j).natAbs) hb).trans
        (Finset.le_sup (f := fun a => S.sup fun b => Finset.univ.sup fun j => (a j-b j).natAbs) ha))
  change |a i - b i| ≤ (M:ℤ)
  rw [← Int.natCast_natAbs]
  exact_mod_cast bound.trans hSM

theorem natBox_bounds {M : ℕ} {a : Fin n → ℤ} (ha : a ∈ natBox n M) (i : Fin n) :
    0 ≤ a i ∧ a i ≤ M := by
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
  change 0 ≤ ((u i).val:ℤ) ∧ ((u i).val:ℤ) ≤ (M:ℤ)
  exact ⟨Int.natCast_nonneg _,by exact_mod_cast Nat.le_of_lt_succ (u i).isLt⟩

theorem cut_dvd {L : Type*} [Field L] {r : ℕ} {F E B G : LaurentRing L r}
    (hB : B ∈ (Ideal.span ({F,E} : Set (LaurentRing L r))).radical)
    (hG : Prime G) (hf : G ∣ F) (he : G ∣ E) : G ∣ B := by
  obtain ⟨m,hm⟩ := Ideal.mem_radical_iff.mp hB
  have incl : Ideal.span ({F,E} : Set (LaurentRing L r)) ≤ Ideal.span {G} := by
    apply Ideal.span_le.mpr
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact Ideal.mem_span_singleton.mpr hf
    exact Ideal.mem_span_singleton.mpr he
  exact hG.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp (incl hm))

/-- Uniform specialized slab factor, in split torus coordinates. The integer
    bound and single principal open are chosen BEFORE the residue field, base
    point, torus rank, integral matrix or coset twist. The exceptional equation
    itself is avoided, not just an auxiliary sparse certificate. -/
theorem uniform_slab_test {R : Type*} [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K]
    (F E : LaurentRing K n) (hF : Irreducible F) (hE : ¬ F ∣ E)
    (hspan : FullQ (supportDirections F)) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ d : R, d ≠ 0 ∧ ∃ φ : Localization.Away d →+* K, Function.Injective φ ∧
      (∀ x : R, φ (algebraMap R _ x) = algebraMap R K x) ∧
      ∃ F' E' : AddMonoidAlgebra (Localization.Away d) (RowZ n),
        mapRingHom _ φ F' = F ∧ mapRingHom _ φ E' = E ∧
        ∀ (L : Type*) [Field L] [CharZero L] (η : Localization.Away d →+* L) (r : ℕ), 0 < r →
        ∀ D : (Fin n → ℤ) →+ (Fin r → ℤ), FullQ (LinearMap.range D.toIntLinearMap) →
        (∀ a : Fin n → ℤ, D a = 0 → (∀ i, |a i| ≤ (M:ℤ)) → a = 0) →
        ∀ c : Multiplicative (Fin n → ℤ) →* Lˣ,
        ∃ G : LaurentRing L r, Irreducible G ∧ G ∣ coset D c (mapRingHom _ η F') ∧
          ¬ G ∣ coset D c (mapRingHom _ η E') ∧
          (2 ≤ r → ∀ (a : Fin r → ℤ) (t : L), ¬ Associated G (single a 1 - single 0 t)) := by
  classical
  let S := F.coeff.support
  obtain ⟨M,hM,B,hB,hsel⟩ := prepare_slab F E hF hE hspan (max 1 (diameter S))
  obtain ⟨d,hd,φ,hinj,hcomm,F',E',B',ef,ee,eb,hs⟩ := spread_bad_family (R := R) F E B hB
  refine ⟨M,(le_max_left ..).trans hM,d,hd,φ,hinj,hcomm,F',E',ef,ee,?_⟩
  intro L _ _ η r hr D hD short c
  let FF := mapRingHom _ η F'
  let EE := mapRingHom _ η E'
  obtain ⟨sf,_,sb,bad⟩ := hs L η
  change FF.coeff.support = F.coeff.support at sf
  obtain ⟨w,hw⟩ := normalized_pullback D hD hr
  obtain ⟨j,hb,hsj,hwidth⟩ := hsel (w.comp D) hw
  let BB := mapRingHom _ η (B' j)
  have sB : BB.coeff.support = (B j).coeff.support := sb j
  have hnF : FF ≠ 0 := by
    obtain ⟨a,ha⟩ := support_ne hF.ne_zero
    intro e; rw [← sf,e] at ha; simp at ha
  have hnB : BB ≠ 0 := by
    obtain ⟨a,ha⟩ := support_ne hb
    intro e; rw [← sB,e] at ha; simp at ha
  have injF : Set.InjOn D (↑FF.coeff.support : Set (RowZ n)) := by
    rw [sf]
    exact short_inj_support D short S ((le_max_right ..).trans hM)
  have injB : Set.InjOn D (↑BB.coeff.support : Set (RowZ n)) := by
    rw [sB]
    exact (no_short_injective D M short (natBox n M) (fun a ha i => natBox_bounds ha i)).mono hsj
  let f := coset D c FF
  let b := coset D c BB
  let e := coset D c EE
  have bound : (f.coeff.support.card-1 : ℕ)*directionalWidth w b < directionalWidth w f := by
    dsimp only [f,b]
    rw [coset_card D c injF,coset_width D c hnB injB,coset_width D c hnF injF,sf,
      width_of_same_support (w.comp D) hb sB,width_of_same_support (w.comp D) hF.ne_zero sf]
    exact hwidth
  obtain ⟨G,hG,hGF,hGB⟩ := slab_factor w (coset_nonzero D c hnF injF) (coset_nonzero D c hnB injB) bound
  let _ : UniqueFactorizationMonoid (LaurentRing L r) := laurent_ufd
  obtain ⟨proper,exc⟩ := badIdeal_proper (bad j)
  have exc' : b ∈ (Ideal.span ({f,e} : Set (LaurentRing L r))).radical := by
    obtain ⟨m,hm⟩ := Ideal.mem_radical_iff.mp exc
    refine Ideal.mem_radical_iff.mpr ⟨m,?_⟩
    have h := Ideal.mem_map_of_mem (coset D c).toRingHom hm
    rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,map_pow] at h
    exact h
  refine ⟨G,hG,hGF,fun he => hGB (cut_dvd exc' hG.prime hGF he),?_⟩
  intro hr' a t
  have dir : supportDirections FF = supportDirections F := by simp only [supportDirections,sf]
  have hdim : 2 ≤ Module.finrank ℤ (supportDirections f) := by
    dsimp [f]
    rw [coset_directions D c injF,dir]
    exact hr'.trans (fullQ_rank (fullQ_map hspan D hD))
  exact survivor_not_binomial hGF hGB
    (consequence_properSums (properSums_coset D c injF proper) hG.prime hGF) a t (escapes_cyclic f hdim a)

end EAC.ResultI.Count.HP.Path.Relative.Slab
end
