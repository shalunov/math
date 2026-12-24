import IUMarkedSoleckiCofinalStock

namespace InvariantsUniversality.MarkedFreeze.Solecki
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped Classical Topology
noncomputable section

def bitJoin (a b : Cantor) : Cantor := fun i=>a i || b i
theorem bitJoin_continuous : Continuous (fun q : Cantor×Cantor=>bitJoin q.1 q.2) := by
  apply continuous_pi
  intro i
  let f : Bool×Bool→Bool := fun q=>q.1 || q.2
  have hf : Continuous f := continuous_of_discreteTopology
  have hx : Continuous (fun q : Cantor×Cantor=>q.1 i) := (continuous_apply i).comp continuous_fst
  have hy : Continuous (fun q : Cantor×Cantor=>q.2 i) := (continuous_apply i).comp continuous_snd
  exact hf.comp (hx.prodMk hy)

@[simp] theorem support_bitJoin (a b : Cantor) : support (bitJoin a b)=support a∪support b := by
  ext i
  simp [support,bitJoin,Bool.or_eq_true]
theorem bitJoin_self (a : Cantor) : bitJoin a a=a := by funext i; simp [bitJoin]
theorem support_inj : Function.Injective support := by
  intro a b h
  simpa only [encode_support] using congrArg encodeSet h
theorem tailCut_join (n : ℕ) (a b : Cantor) :
    bitJoin (tailCut n a) (tailCut n b)=tailCut n (bitJoin a b) := by
  funext i
  by_cases hi : i<n <;> simp [bitJoin,tailCut,hi]
theorem tailCut_encode (n : ℕ) (S : Set ℕ) : tailCut n (encodeSet S)=encodeSet (S∩Ici n) := by
  apply support_inj
  rw [tailCut_support,support_encodeSet,support_encodeSet]

namespace BigCompact

theorem inter {I : BorelNatIdeal} {K L : Set Cantor} (hK : BigCompact I K) (hL : BigCompact I L) :
    BigCompact I (K∩L) := by
  refine ⟨hK.1.inter_right hL.1.isClosed,?hHer,?_⟩
  case hHer =>
    intro x y h hY
    exact ⟨hK.2.1 h hY.1,hL.2.1 h hY.2⟩
  intro S hS
  obtain ⟨n,hn⟩ := hK.2.2 S hS
  obtain ⟨m,hm⟩ := hL.2.2 S hS
  refine ⟨max n m,⟨hK.2.1 ?_ hn,hL.2.1 ?_ hm⟩⟩
  · simp only [support_encodeSet]
    exact inter_subset_inter_right _ (Ici_subset_Ici.mpr (le_max_left _ _))
  · simp only [support_encodeSet]
    exact inter_subset_inter_right _ (Ici_subset_Ici.mpr (le_max_right _ _))

theorem tail_image {I : BorelNatIdeal} {K : Set Cantor} (hK : BigCompact I K) (n : ℕ) :
    BigCompact I (tailCut n '' K) := by
  refine ⟨hK.1.image (tailCut_continuous n),?_,?_⟩
  · rintro x _ hxy ⟨a,ha,rfl⟩
    have hxa : support x⊆support a := hxy.trans (by rw [tailCut_support]; exact inter_subset_left)
    have fix : tailCut n x=x := by
      apply support_inj
      rw [tailCut_support]
      refine inter_eq_left.mpr (hxy.trans ?_)
      rw [tailCut_support]
      exact inter_subset_right
    exact ⟨x,hK.2.1 hxa ha,fix⟩
  · intro S hS
    obtain ⟨m,hm⟩ := hK.2.2 S hS
    refine ⟨max m n,encodeSet (S∩Ici m),hm,?_⟩
    rw [tailCut_encode,inter_assoc,Ici_inter_Ici]
end BigCompact

theorem smaller_pair_closed (I : BorelNatIdeal) (hNo : NoRK I)
    {K : Set Cantor} (hK : BigCompact I K) :
    ∃ L : Set Cantor,BigCompact I L ∧ ∀ x∈L,∀ y∈L,bitJoin x y∈K := by
  obtain ⟨B,bB,cof⟩ := exists_cofinal_bigCompacts I hNo
  let E (n : ℕ) (x : Cantor) : Set Cantor := {y | tailCut n (bitJoin x y)∈K}
  have cE (n : ℕ) (x : Cantor) : IsClosed (E n x) := hK.1.isClosed.preimage
    ((tailCut_continuous n).comp (bitJoin_continuous.comp (continuous_const.prodMk continuous_id)))
  have hE (n : ℕ) (x : Cantor) : Hereditary (E n x) := by
    intro y z h hZ
    apply hK.2.1 _ hZ
    simp only [tailCut_support,support_bitJoin]
    exact inter_subset_inter_left _ (union_subset_union_right _ h)
  have absorbSections (x : Cantor) (hx : x∈idealTape I) : idealTape I ⊆ ⋃ n,E n x := by
    intro y hy
    obtain ⟨n,hn⟩ := hK.2.2 (support x∪support y) (I.union _ _ hx hy)
    have he : encodeSet ((support x∪support y)∩Ici n)=tailCut n (bitJoin x y) := by
      rw [←support_bitJoin,←tailCut_support,encode_support]
    exact mem_iUnion.mpr ⟨n,(show tailCut n (bitJoin x y)∈K from he ▸ hn)⟩
  let D (n i : ℕ) : Set Cantor := {x | B i ⊆ E n x}
  have cD (n i : ℕ) : IsClosed (D n i) := by
    have he : D n i = ⋂ a : B i,{x | tailCut n (bitJoin x a.val)∈K} := by
      ext x
      constructor
      · intro h
        exact mem_iInter.mpr fun a=>h a.property
      · intro h y hy
        exact mem_iInter.mp h ⟨y,hy⟩
    rw [he]
    exact isClosed_iInter fun a=>hK.1.isClosed.preimage
      ((tailCut_continuous n).comp (bitJoin_continuous.comp (continuous_id.prodMk continuous_const)))
  have hD (n i : ℕ) : Hereditary (D n i) := by
    intro x y h hy a ha
    have hh := hy ha
    apply hK.2.1 _ hh
    simp only [tailCut_support,support_bitJoin]
    exact inter_subset_inter_left _ (union_subset_union_left _ h)
  have covers : idealTape I ⊆ ⋃ p : ℕ×ℕ,D p.1 p.2 := by
    intro x hx
    have hn : ∃ n,¬Small I (E n x) := by
      by_contra! h
      exact idealTape_nonsmall I (small_mono (absorbSections x hx)
        (small_iUnion_countable I hNo (fun n=>E n x) h))
    obtain ⟨n,hn⟩ := hn
    have hbig : BigCompact I (E n x) := ⟨(cE n x).isCompact,hE n x,
      (nonsmall_iff_absorbs I (cE n x).isCompact (hE n x)).mp hn⟩
    obtain ⟨i,hi⟩ := cof _ hbig
    exact mem_iUnion.mpr ⟨(n,i),hi⟩
  have hp : ∃ p : ℕ×ℕ,¬Small I (D p.1 p.2) := by
    by_contra! h
    exact idealTape_nonsmall I (small_mono covers
      (small_iUnion_countable I hNo (fun p : ℕ×ℕ=>D p.1 p.2) h))
  obtain ⟨⟨n,i⟩,hp⟩ := hp
  have dbig : BigCompact I (D n i) :=
    ⟨(cD n i).isCompact,hD n i,(nonsmall_iff_absorbs I (cD n i).isCompact (hD n i)).mp hp⟩
  let L := D n i∩B i
  have hL : BigCompact I L := dbig.inter (bB i)
  refine ⟨tailCut n '' L,hL.tail_image n,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (tailCut_join n x y).symm ▸ (hx.1 hy.2)

structure DyadicBank (I : BorelNatIdeal) where
  cells : ℕ→Set Cantor
  big : ∀ n,BigCompact I (cells n)
  zero : cells 0=univ
  descending : Antitone cells
  triple : ∀ n,∀ x∈cells (n+1),∀ y∈cells (n+1),∀ z∈cells (n+1),
    bitJoin (bitJoin x y) z∈cells n
  cofinal : ∀ L : Set Cantor,BigCompact I L → ∃ n,cells n⊆L

theorem exists_dyadicBank (I : BorelNatIdeal) (hNo : NoRK I) : Nonempty (DyadicBank I) := by
  obtain ⟨B,hB,cof⟩ := exists_cofinal_bigCompacts I hNo
  have root : BigCompact I univ :=
    ⟨isCompact_univ,(by intro x y hxy hy; trivial),fun _ _=>⟨0,trivial⟩⟩
  have step (K L : Set Cantor) (hK : BigCompact I K) (hL : BigCompact I L) :
      ∃ Q : {Q : Set Cantor | BigCompact I Q}, Q.val⊆K∩L ∧
        ∀ x∈Q.val,∀ y∈Q.val,∀ z∈Q.val,bitJoin (bitJoin x y) z∈K := by
    obtain ⟨P,hP,hPP⟩ := smaller_pair_closed I hNo (hK.inter hL)
    obtain ⟨Q,hQ,hQQ⟩ := smaller_pair_closed I hNo hP
    have hp : P⊆K∩L := fun x hx=>bitJoin_self x ▸ hPP x hx x hx
    have hq : Q⊆P := fun x hx=>bitJoin_self x ▸ hQQ x hx x hx
    exact ⟨⟨Q,hQ⟩,hq.trans hp,fun x hx y hy z hz=>(hPP _ (hQQ x hx y hy) z (hq hz)).1⟩
  let S (n : ℕ) (x : {Q : Set Cantor | BigCompact I Q}) :=
    (step x.val (B n) x.property (hB n)).choose
  let run : ℕ→{Q : Set Cantor | BigCompact I Q} := Nat.rec ⟨univ,root⟩ S
  have hstep (n : ℕ) : (run (n+1)).val⊆(run n).val∩B n :=
    (step (run n).val (B n) (run n).property (hB n)).choose_spec.1
  refine ⟨⟨fun n=>(run n).val,fun n=>(run n).property,rfl,?_,?_,?_⟩⟩
  · apply antitone_nat_of_succ_le
    intro n
    exact (hstep n).trans inter_subset_left
  · intro n
    exact (step (run n).val (B n) (run n).property (hB n)).choose_spec.2
  · intro L hL
    obtain ⟨n,hn⟩ := cof L hL
    exact ⟨n+1,(hstep n).trans (inter_subset_right.trans hn)⟩

end
end InvariantsUniversality.MarkedFreeze.Solecki

#print axioms InvariantsUniversality.MarkedFreeze.Solecki.smaller_pair_closed
#print axioms InvariantsUniversality.MarkedFreeze.Solecki.exists_dyadicBank
