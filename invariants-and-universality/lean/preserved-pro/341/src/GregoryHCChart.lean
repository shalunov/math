import IUGregoryActualGammaOneBaireComplete
import IUGregoryActualGammaLiteralChartMarkedReceipts
namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical
theorem actual_HC_closed_hull_initial_address_and_rank_join
    (seed : Set ActualHC) (hc : seed.Countable) (physicalRoot : ActualHC) :
    ∃ (H : Set ActualHC) (N : CountableActualHCPresentation H)
      (e : ℕ≃N.RankSet) (root : ℕ),
      seed⊆H ∧ N.value root=physicalRoot ∧
      (∀ k,N.value k=physicalRoot→k=root) ∧
      N.value N.omegaAddress=HCUniverse.omega ∧
      (∀ n,N.value (N.numAddress n)=HCUniverse.numeral n) ∧
      ∀ a,(e (N.rankAddress e a)).val=HCUniverse.rank (N.value a) := by
  obtain ⟨H,hH,hSeed⟩ := ActualHCHull_exists (insert physicalRoot seed) (hc.insert _)
  obtain ⟨N⟩ := CountableActualHCPresentation.exists_of_hull hH
  obtain ⟨e⟩ := N.rankEnumeration_exists
  obtain ⟨root,hRoot⟩ := N.covers (hSeed (Or.inl rfl))
  exact ⟨H,N,e,root,fun _ h=>hSeed (Or.inr h),hRoot,
    fun _ h=>N.value.injective (h.trans hRoot.symm),
    N.omega_read,N.numeral_read,N.rankAddress_read e⟩
namespace PhysicalHCReading

variable {A : Type*} {E : ℕ→ℕ→Bool} (M : PhysicalHCReading (A:=A) E)
variable (ns : ℕ→A) (hNum : ∀ n,M.val (ns n)=HCUniverse.numeral n)

include hNum in
/-- Materialize the live literal raw chart of this exact occupied HC
root and read back the original formula's placement at that same
raw address. No numeral address graph, truth table, or different
root is chosen. -/
theorem originalLiteralPhysicalChart_of_occupied_root
    {n : ℕ} (p : Formula n) {a : A} (h : M.val a=p.physicalSetCode) :
    ∃ chart : List ℕ→ℕ, chart []=M.raw a ∧
      ExactLiteralGammaRawAddressChart (E:=E) (M.nums ns) ⟨n,p⟩ chart ∧
      ActualGammaFormulaPlacement (E:=E) (M.nums ns) n 0 p (M.raw a) ∧
      ∀ (w : List ℕ) (q : PackedLiteralGammaFormula),
        literalGammaAt ⟨n,p⟩ w=some q →
          ∃ b : A, M.raw b=chart w ∧ M.val b=q.2.physicalSetCode := by
  let packed : PackedLiteralGammaFormula := ⟨n,p⟩
  have hit (w : List ℕ) :
      ∃ v : A,∀ q,literalGammaAt packed w=some q→M.val v=q.2.physicalSetCode := by
    cases e : literalGammaAt packed w with
    | none =>
      refine ⟨a,fun _ bad=>?_⟩
      cases bad
    | some q =>
      obtain ⟨v,hv⟩ := M.gammaLiteralAt_exists_from_physical w h e
      refine ⟨v,fun r er=>?_⟩
      exact (Option.some.inj er) ▸ hv
  choose place chosen using hit
  let chart (w : List ℕ) := M.raw (place w)
  have valAt (w : List ℕ) (q : PackedLiteralGammaFormula)
      (hw : literalGammaAt packed w=some q) : M.val (place w)=q.2.physicalSetCode :=
    chosen w q hw
  have root : place []=a := M.val.injective ((valAt [] packed rfl).trans h.symm)
  have checked : ExactLiteralGammaRawAddressChart (E:=E) (M.nums ns) packed chart := by
    intro w k q hW
    have hv := valAt w ⟨k,q⟩ hW
    cases q with
    | equal i j =>
      exact M.physical_atom_of_eq ns hNum 0 ![i,j] hv
    | relation l e =>
      exact M.physical_atom_of_eq ns hNum (l+1) e hv
    | @neg k q =>
      have child : literalGammaAt packed (w++[0])=some ⟨k,q⟩ := by
        simpa only [literalGammaChild,ite_true] using
          literalGammaAt_snoc packed ⟨k,.neg q⟩ w 0 hW
      obtain ⟨body,hBody,hPair⟩ := M.physical_body_of_eq ns hNum 1 q.physicalSetCode hv
      have e := M.val.injective (hBody.trans (valAt (w++[0]) ⟨k,q⟩ child).symm)
      rw [e] at hPair
      exact hPair
    | @existsOne k q =>
      have child : literalGammaAt packed (w++[0])=some ⟨k+1,q⟩ := by
        simpa only [literalGammaChild,ite_true] using
          literalGammaAt_snoc packed ⟨k,.existsOne q⟩ w 0 hW
      obtain ⟨body,hBody,hPair⟩ := M.physical_body_of_eq ns hNum 2 q.physicalSetCode hv
      have e := M.val.injective (hBody.trans (valAt (w++[0]) ⟨k+1,q⟩ child).symm)
      rw [e] at hPair
      exact hPair
    | @conjunction k qs =>
      let code (i : ℕ) := (qs i).physicalSetCode
      obtain ⟨body,hBody,hPair⟩ := M.physical_body_of_eq ns hNum 3 (HCUniverse.listed code) hv
      have coincide (i : ℕ) : M.val (place (w++[i]))=code i :=
        valAt _ ⟨k,qs i⟩ (literalGammaAt_snoc packed ⟨k,.conjunction qs⟩ w i hW)
      have whole := M.physical_listed_of_eq code hBody
      refine ⟨M.raw body,hPair,?_⟩
      intro y₀
      constructor
      · intro hy
        obtain ⟨i,v,rawV,valV⟩ := whole.2 y₀ hy
        have e := M.val.injective (valV.trans (coincide i).symm)
        exact ⟨i,(congrArg M.raw e.symm).trans rawV⟩
      · rintro ⟨i,e⟩
        obtain ⟨v,valV,rawV⟩ := whole.1 i
        have same := M.val.injective (valV.trans (coincide i).symm)
        rw [same] at rawV
        rw [← e]
        exact rawV
  have atRoot : chart []=M.raw a := congrArg M.raw root
  have placed : ActualGammaFormulaPlacement (E:=E) (M.nums ns) n 0 p (chart []) :=
    checked.actualPlacement p (base:=n) (d:=0) rfl [] rfl
  exact ⟨chart,atRoot,checked,atRoot ▸ placed,fun w q live=>⟨place w,rfl,valAt w q live⟩⟩

end PhysicalHCReading

/-- Construct one actual closed countable transitive hull with the physical
original formula and all seed objects. The same N numbers that hull, the same e
numbers its true rank range, and the same N houses the whole live literal chart. -/
theorem actual_HC_closed_hull_original_literal_complete_chart
    {n : ℕ} (p : Formula n) (seed : Set ActualHC) (hc : seed.Countable) :
    ∃ (H : Set ActualHC) (N : CountableActualHCPresentation H)
      (e : ℕ≃N.RankSet) (root : ℕ) (chart : List ℕ→ℕ),
      seed⊆H ∧ N.value root=p.physicalSetCode ∧
      OmegaStandard N.memBits N.numAddress N.omegaAddress ∧
      (∀ a,(e (N.rankAddress e a)).val=HCUniverse.rank (N.value a)) ∧
      chart []=root ∧
      ExactLiteralGammaRawAddressChart (E:=N.memBits) N.numAddress ⟨n,p⟩ chart ∧
      ActualGammaFormulaPlacement (E:=N.memBits) N.numAddress n 0 p root ∧
      ∀ (w : List ℕ) (q : PackedLiteralGammaFormula),
        literalGammaAt ⟨n,p⟩ w=some q →
          N.value (chart w)=q.2.physicalSetCode := by
  obtain ⟨H,N,e,root,contained,hRoot,_unique,_omega,hNum,rank⟩ :=
    actual_HC_closed_hull_initial_address_and_rank_join seed hc p.physicalSetCode
  have originalRoot : N.physical.val root=p.physicalSetCode := hRoot
  have numerals (k : ℕ) : N.physical.val (N.numAddress k)=HCUniverse.numeral k := hNum k
  obtain ⟨chart,rootAt,frames,placement,live⟩ :=
    N.physical.originalLiteralPhysicalChart_of_occupied_root N.numAddress numerals p originalRoot
  refine ⟨H,N,e,root,chart,contained,hRoot,N.standard,rank,rootAt,frames,placement,?_⟩
  intro w q hw
  obtain ⟨b,same,hv⟩ := live w q hw
  change b=chart w at same
  exact same ▸ hv

/-- The five genuine positive HC seed objects of the original analytic
certificate get addresses in the very same N as sigma and its own Infinity.
This gives an actual unrelativized chart, not a supplied root or assumed hTop. -/
theorem actual_analytic_HC_seed_addresses_and_complete_original_chart
    (F : Set ForbiddenCylinder) (tree fixed picked yes no : ActualHC) :
    ∃ (H : Set ActualHC) (N : CountableActualHCPresentation H)
      (e : ℕ≃N.RankSet) (root : ℕ) (chart : List ℕ→ℕ)
      (ta fi pk yi ni : ℕ),
      N.value root=(analyticCommitmentSentence F).physicalSetCode ∧
      N.value ta=tree ∧ N.value fi=fixed ∧ N.value pk=picked ∧
      N.value yi=yes ∧ N.value ni=no ∧
      OmegaStandard N.memBits N.numAddress N.omegaAddress ∧
      (∀ a,(e (N.rankAddress e a)).val=HCUniverse.rank (N.value a)) ∧
      chart []=root ∧
      ExactLiteralGammaRawAddressChart
        (E:=N.memBits) N.numAddress ⟨0,analyticCommitmentSentence F⟩ chart ∧
      N.value (chart [1,0])=infiniteDomainSentence.physicalSetCode ∧
      ActualGammaFormulaPlacement (E:=N.memBits) N.numAddress 0 0
        infiniteDomainSentence (chart [1,0]) := by
  let seed : Set ActualHC := insert tree (insert fixed (insert picked (insert yes {no})))
  have hc : seed.Countable :=
    ((((Set.countable_singleton no).insert yes).insert picked).insert fixed).insert tree
  obtain ⟨H,N,e,root,chart,inH,hRoot,omega,rank,atRoot,frames,_rootPlacement,live⟩ :=
    actual_HC_closed_hull_original_literal_complete_chart (analyticCommitmentSentence F) seed hc
  obtain ⟨ta,hTa⟩ := N.covers (inH (show tree∈seed by simp [seed]))
  obtain ⟨fi,hFi⟩ := N.covers (inH (show fixed∈seed by simp [seed]))
  obtain ⟨pk,hPk⟩ := N.covers (inH (show picked∈seed by simp [seed]))
  obtain ⟨yi,hYi⟩ := N.covers (inH (show yes∈seed by simp [seed]))
  obtain ⟨ni,hNi⟩ := N.covers (inH (show no∈seed by simp [seed]))
  have own := analyticGamma_own_infinity_address F
  exact ⟨H,N,e,root,chart,ta,fi,pk,yi,ni,hRoot,hTa,hFi,hPk,hYi,hNi,
    omega,rank,atRoot,frames,live [1,0] ⟨0,infiniteDomainSentence⟩ own,
    frames.actualPlacement infiniteDomainSentence (base:=0) (d:=0) rfl [1,0] own⟩

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.actual_HC_closed_hull_initial_address_and_rank_join
#print axioms InvariantsUniversality.GregoryFragment.PhysicalHCReading.originalLiteralPhysicalChart_of_occupied_root
#print axioms InvariantsUniversality.GregoryFragment.actual_HC_closed_hull_original_literal_complete_chart
#print axioms InvariantsUniversality.GregoryFragment.actual_analytic_HC_seed_addresses_and_complete_original_chart
