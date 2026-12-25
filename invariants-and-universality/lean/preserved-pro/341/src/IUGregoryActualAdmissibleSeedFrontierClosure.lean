import IUGregoryActualAdmissibleLogicalAgendaClosure
import IUGregoryActualAdmissibleSeedAxiomInference

open Set Function
open scoped Classical
universe seedD

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

/-- The supplied input argument packet is literally the one used by
every row of the fixed input tuple. Its anchor is just a natural raw
address; no truth or parser recognition is required at that anchor. -/
theorem actual_seed_arguments_agree
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {yes no n anchor args : ℕ}
    (C : NamedRawFrontierCodec E nums yes no)
    (ext : ∀ a b,(∀ x,rawMem E x a↔rawMem E x b)→a=b)
    (t : Fin n→ℕ) (p : ℕ)
    (assigned : ModelsSetPair (rawMem E) (C.packet ⟨n,anchor,t⟩) anchor args) :
    ModelsSetPair (rawMem E) (C.packet ⟨n,p,t⟩) p args := by
  obtain ⟨read,_,src,dst,_,_⟩ := C.two_sites_same_args ext t anchor p
  exact (src.components_unique assigned).2 ▸ dst

/-- Adding a required input formula preserves open consistency:
the negative alternative closes by the explicit bounded admitted
seed leaf, and then the real two-child split forces the positive one.
This is valid even though the full input is only Σ₁ presented. -/
theorem actual_seed_request_respects_closure
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega yes no n anchor args : ℕ}
    [DecidableEq SignedRawSite] (H : OmegaStandard E nums omega)
    (C : NamedRawFrontierCodec E nums yes no)
    (ext : ∀ a b,(∀ x,rawMem E x a↔rawMem E x b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E)) (union : HasInternalUnion (rawMem E))
    (rule : ℕ→ℕ→ℕ→Prop)
    (structural : ∀ j e c,RawSignedStructuralRule (rawMem E) yes no j e c→ rule j e c)
    {Γ : Set (Formula n)} (A : ActualOriginalAdmittedTheory.{seedD} (E:=E) nums B n Γ)
    (t : Fin n→ℕ)
    (assigned : ModelsSetPair (rawMem E) (C.packet ⟨n,anchor,t⟩) anchor args)
    (seedLeaf : ∀ j e c,
      RawAdmittedSeedClash (rawMem E)
        (fun p y z=>A.q.realize (rawMem E) ![A.param,nums n,p,y,z]) no args j e →
      rule j e c)
    (r : ActualSeedRow A) :
    (actualSeedRequest t r).RespectsClosure (CertifiedRawFrontier C rule) := by
  intro s _ alt
  let site : NamedRawSite := ⟨n,r.val.1,t⟩
  have neg : CertifiedRawFrontier C rule (insert (false,site) s) := by
    obtain ⟨ctx,hCtx⟩ := exists_actual_finiteFrontier H ins C.row (insert (false,site) s)
    let row := C.row (false,site)
    obtain ⟨payload,hPayload⟩ := pair r.val.2.1 r.val.2.2
    obtain ⟨evidence,hEvidence⟩ := pair row payload
    refine actual_closed_leaf_frontier H C pair ins union rule hCtx (seedLeaf ctx evidence _ ?_)
    exact ⟨row,payload,r.val.1,r.val.2.1,r.val.2.2,hEvidence,hPayload,
      rawFiniteFrontier_reads_site C hCtx (Finset.mem_insert_self _ _),
      C.packet site,C.row_exact (false,site),actual_seed_arguments_agree C ext t _ assigned,r.property⟩
  obtain ⟨ctx,hCtx⟩ := exists_actual_finiteFrontier H ins C.row s
  exact actual_classical_split_frontier H C pair ins union rule structural hCtx site
    (alt (true,site) rfl) neg

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_seed_request_respects_closure
