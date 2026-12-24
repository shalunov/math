import IUPrimeExtensionBorelRanks

open Set Function MeasureTheory Topology Ordinal Order
open scoped Classical
namespace InvariantsUniversality.PrimeExtension

abbrev CubeCellName := Σ n : ℕ,PrimeWord n

def cubeCell (p : CubeCellName) : Set Cantor := {x | wordRead p.1 x = p.2}

theorem cubeCell_open (p : CubeCellName) : IsOpen (cubeCell p) :=
  (isOpen_discrete ({p.2} : Set (PrimeWord p.1))).preimage (continuous_wordRead _)

theorem cubeCell_closed (p : CubeCellName) : IsClosed (cubeCell p) :=
  isClosed_eq (continuous_wordRead _) continuous_const

theorem cubeCell_equals_cylinder (x : Cantor) (n : ℕ) :
    cubeCell ⟨n,wordRead n x⟩ = PiNat.cylinder x n := by
  ext y
  constructor
  · intro h i hi
    exact congrFun h ⟨i,hi⟩
  · intro h
    funext i
    exact h _ i.isLt

theorem open_covered_by_countable_cubeCells (A : Set Cantor) (hA : IsOpen A)
    {e : ℕ→CubeCellName} (he : Surjective e) :
    A = ⋃ n : ℕ, if cubeCell (e n) ⊆ A then cubeCell (e n) else ∅ := by
  ext x
  rw [mem_iUnion]
  constructor
  · intro hx
    obtain ⟨_,⟨y,n,rfl⟩,hy,hs⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ=>Bool)).exists_subset_of_mem_open hx hA
    obtain ⟨j,hj⟩ := he ⟨n,wordRead n y⟩
    use j
    rw [hj,cubeCell_equals_cylinder,ite_eq_left hs]
    exact hy
  · rintro ⟨n,hn⟩
    by_cases he : cubeCell (e n) ⊆ A
    · exact he (by simpa only [ite_eq_left he] using hn)
    · simp only [ite_eq_right he,mem_empty_iff_false] at hn

def rankSection (U : Set (Cantor×Cantor)) (p : Cantor) : Set Cantor :=
  {x | (p,x) ∈ U}

def universalOfRank (a : Ordinal.{0}) (U : Set (Cantor×Cantor)) : Prop :=
  PrimeSigma a U ∧ ∀ S : Set Cantor,PrimeSigma a S → ∃ p,rankSection U p = S

theorem universal_rank_one : ∃ U,universalOfRank 1 U := by
  let : Nonempty CubeCellName := ⟨⟨0,Fin.elim0⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat CubeCellName
  let U : Set (Cantor×Cantor) := {p | ∃ n,p.1 n=true ∧ p.2∈cubeCell (e n)}
  have eq : U = ⋃ n, ({p : Cantor×Cantor | p.1 n=true} ∩
      (Prod.snd : Cantor×Cantor→Cantor) ⁻¹' cubeCell (e n)) := by ext p; simp [U]
  have ho : IsOpen U := by
    rw [eq]
    exact isOpen_iUnion (fun n=>
      ((isOpen_discrete ({true} : Set Bool)).preimage ((continuous_apply n).comp
        (continuous_fst : Continuous (Prod.fst : Cantor×Cantor→Cantor)))).inter
          ((cubeCell_open _).preimage continuous_snd))
  refine ⟨U,PrimeSigma.openSet 1 U ho,?_⟩
  intro S hS
  let p : Cantor := fun n=>decide (cubeCell (e n) ⊆ S)
  refine ⟨p,?_⟩
  rw [open_covered_by_countable_cubeCells S (PrimeSigma.rankOne.mp hS) he]
  ext x
  simp only [rankSection,U,p,mem_ofPred_eq,decide_eq_true_eq,mem_iUnion]
  constructor
  · rintro ⟨n,h,hn⟩
    exact ⟨n,by simpa only [ite_eq_left h] using hn⟩
  · rintro ⟨n,hn⟩
    by_cases h : cubeCell (e n) ⊆ S
    · exact ⟨n,h,by simpa only [ite_eq_left h] using hn⟩
    · simp only [ite_eq_right h,mem_empty_iff_false] at hn

theorem normal_complement_union {a : Ordinal.{0}} (h1 : 1<a) {S : Set Cantor}
    (hS : PrimeSigma a S) :
    ∃ (b : ℕ→Ordinal.{0}) (T : ℕ→Set Cantor), (∀ i,1≤b i) ∧ (∀ i,b i<a) ∧
      (∀ i,PrimeSigma (b i) (T i)) ∧ S = ⋃ i,(T i)ᶜ := by
  cases hS with
  | countableUnion _ b T h₁ h₂ h₃ => exact ⟨b,T,h₁,h₂,h₃,rfl⟩
  | openSet _ S h =>
    let : Nonempty CubeCellName := ⟨⟨0,Fin.elim0⟩⟩
    obtain ⟨e,he⟩ := exists_surjective_nat CubeCellName
    let A (n : ℕ) := if cubeCell (e n) ⊆ S then cubeCell (e n) else ∅
    have hc (n : ℕ) : IsClosed (A n) := by
      by_cases hs : cubeCell (e n) ⊆ S
      · simpa only [A,ite_eq_left hs] using cubeCell_closed (e n)
      · simp [A,hs]
    refine ⟨fun _=>1,fun n=>(A n)ᶜ,fun _=>le_rfl,fun _=>h1,
      fun i=>PrimeSigma.openSet 1 _ (hc i).isOpen_compl,?_⟩
    simpa only [compl_compl] using open_covered_by_countable_cubeCells S h he

def rankUnpack (p : Cantor) (n : ℕ) : Cantor := fun i=>p (Nat.pair n i)
def rankPack (p : ℕ→Cantor) : Cantor := fun i=>p i.unpair.1 i.unpair.2

@[simp] theorem rankUnpack_pack (p : ℕ→Cantor) (n : ℕ) :
    rankUnpack (rankPack p) n = p n := by
  funext i
  simp [rankUnpack,rankPack]

theorem rankUnpack_cont (n : ℕ) : Continuous (fun p=>rankUnpack p n) :=
  continuous_pi (fun i=>continuous_apply (Nat.pair n i))

theorem universal_at_countable_rank (a : Ordinal.{0}) (ha : 1≤a) (hcnt : a<ω₁) :
    ∃ U,universalOfRank a U := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rcases ha.eq_or_lt with h₁|h₁
    · subst a
      exact universal_rank_one
    let L := Ico (1 : Ordinal.{0}) a
    let : Nonempty L := ⟨⟨1,le_rfl,h₁⟩⟩
    let : Countable (Iio a) := (Cardinal.countable_Iio_of_lt_omega_one hcnt).to_subtype
    let eL : L → Iio a := fun x=>⟨x.val,x.property.2⟩
    let : Countable L := (show Injective eL from fun _ _ eq => Subtype.ext (congrArg (fun t : Iio a=>t.val) eq)).countable
    obtain ⟨e,he⟩ := exists_surjective_nat L
    let b (i : ℕ) : Ordinal.{0} := (e i.unpair.1).val
    have hBle (i : ℕ) : 1≤b i := (e i.unpair.1).property.1
    have hBlt (i : ℕ) : b i<a := (e i.unpair.1).property.2
    choose U hU using fun n => ih (b n) (hBlt n) (hBle n) ((hBlt n).trans hcnt)
    let mixed (n : ℕ) : Cantor×Cantor → Cantor×Cantor :=
      fun p=>(rankUnpack p.1 n,p.2)
    have mixc (n : ℕ) : Continuous (mixed n) :=
      ((rankUnpack_cont n).comp continuous_fst).prodMk continuous_snd
    let V := ⋃ n,(mixed n ⁻¹' U n)ᶜ
    have vh : PrimeSigma a V :=
      PrimeSigma.countableUnion a b (fun n=>mixed n ⁻¹' U n) hBle hBlt
        (fun n=>PrimeSigma.preimage (hU n).1 (mixc n))
    refine ⟨V,vh,?_⟩
    intro S hS
    obtain ⟨c,T,hc,hd,hT,heq⟩ := normal_complement_union h₁ hS
    choose j hj using fun n=>he ⟨c n,hc n,hd n⟩
    let pos (n : ℕ) := Nat.pair (j n) n
    have pose : Injective pos := fun _ _ h=>(Nat.pair_eq_pair.mp h).2
    have rank_match (n : ℕ) : b (pos n) = c n := by
      simpa [b,pos] using congrArg Subtype.val (hj n)
    have fulfill (n : ℕ) : ∃ p,rankSection (U (pos n)) p = T n := by
      apply (hU (pos n)).2
      rw [rank_match]
      exact hT n
    choose p hp using fulfill
    choose idle hidle using fun n=>(hU n).2 univ (PrimeSigma.openSet (b n) univ isOpen_univ)
    let bank (n : ℕ) := if n∈range pos then p (invFun pos n) else idle n
    have hit (n : ℕ) : bank (pos n) = p n := by
      simp [bank,Function.leftInverse_invFun pose n]
    have miss (n : ℕ) (h : n∉range pos) : bank n = idle n := by
      exact ite_eq_right h
    refine ⟨rankPack bank,?_⟩
    rw [heq]
    ext x
    change (rankPack bank,x) ∈ V ↔ _
    simp only [V,mem_iUnion,mem_compl_iff,mem_preimage,mixed,rankUnpack_pack]
    constructor
    · rintro ⟨n,hn⟩
      by_cases h : n∈range pos
      · obtain ⟨i,rfl⟩ := h
        refine ⟨i,?_⟩
        rw [hit] at hn
        change x∉rankSection (U (pos i)) (p i) at hn
        simpa only [hp] using hn
      · rw [miss n h] at hn
        change x∉rankSection (U n) (idle n) at hn
        exact False.elim (hn (hidle n ▸ mem_univ x))
    · rintro ⟨i,hi⟩
      refine ⟨pos i,?_⟩
      rw [hit]
      change x∉rankSection (U (pos i)) (p i)
      simpa only [hp] using hi

theorem cantor_borel_strict_pi_rank (a : Ordinal.{0}) (ha : 1≤a) (hcnt : a<ω₁) :
    ∃ S : Set Cantor,MeasurableSet S ∧ ¬ PrimePi a S := by
  obtain ⟨U,hU,univ⟩ := universal_at_countable_rank a ha hcnt
  let S : Set Cantor := {x | (x,x) ∈ U}
  have hr : PrimeSigma a S := hU.preimage (continuous_id.prodMk continuous_id)
  refine ⟨S,hr.measurableSet,?_⟩
  intro h
  obtain ⟨p,hp⟩ := univ Sᶜ h
  have self : p∈Sᶜ ↔ p∈S := by rw [← hp]; rfl
  have p0 : p∉S := fun t => (self.mpr t) t
  exact p0 (self.mp p0)

theorem outer_ideal_at_every_countable_rank (a : Ordinal.{0}) (ha : 1≤a) (hcnt : a<ω₁) :
    ∃ I : BitIdeal ℕ,I.Proper ∧ I.ContainsFinite ∧ I.Borel ∧
      ∀ J : BitIdeal ℕ,J.Proper → I.sets ⊆ J.sets → ¬ PrimePi a J.codes := by
  obtain ⟨S,hS,hPi⟩ := cantor_borel_strict_pi_rank a ha hcnt
  obtain ⟨I,f,hi,hf,mI,hc,hR⟩ := BitRealizer.every_borel_continuous_read_in_all_proper_extensions hS
  refine ⟨I,hi,hf,mI,?_⟩
  intro J hJ inc rank
  apply hPi
  rw [hR J hJ inc]
  exact rank.preimage hc

end InvariantsUniversality.PrimeExtension
