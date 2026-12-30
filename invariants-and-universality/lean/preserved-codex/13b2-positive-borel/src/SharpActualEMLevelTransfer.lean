import SharpActualEMLevelCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ σ τ L M i j u t U X K P r : V.obj}
  {w : Nat → V.obj} {H : V.obj → Prop}

variable {k v Y d : V.obj}

/-- The two whole carriers, evaluated inside their respective
realizing structures. -/
theorem SharpEMRealizationTest.level_transfer (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (dc : V.mem d G.C) :
    ∃ n, sharpEMBodyBound V d n ∧
      ∀ i j u t U X K R O C E S Z B F T a,
      sharpEMRealizingLevel V A γ σ σ L L i u U →
      sharpEMRealizingLevel V A γ σ σ L L j t X →
      relativeLast V (sharpMarkedDefBase V A) i K →
      relativeLast V (sharpMarkedDefBase V A) j R →
      sharpEMCutFrame V A u U O C E S → sharpEMCutFrame V A t X Z B F T →
      V.Map a V.omega U → V.Map a V.omega X → sharpEMFixedPart V A γ a n →
      ((∀ y, V.mem y K → sharpEMInst V U S d a y) ↔
        ∀ y, V.mem y R → sharpEMInst V X T d a y) := by
  obtain ⟨n,c,bound,cc,code⟩ := q.level_code G dc
  refine ⟨n,bound,?_⟩
  intro i j u t U X K R O C E S Z B F T a low high ki rj f g au ax fixed
  obtain ⟨b,b',bu,bx,pa,pb,bi,bj,ba,ba',lift⟩ :=
    sharp_actual_em_repoint_mark_pair low high f g au bound.1 fixed
  have eq := (code _ _ _ _ _ _ _ _ _ low ki f bu bi ba).symm.trans
    ((lift c ((sharp_actual_em_internal_frame_codes G f.2).symm ▸ cc)).trans
      (code _ _ _ _ _ _ _ _ _ high rj g bx bj ba'))
  have ku := (sharp_actual_em_canonical_initial f.1.1 f.1.2
    (ord_mem f.1.1 low.height.2.1) (.inr low.height.2.1) ki).1
  have rx := (sharp_actual_em_canonical_initial g.1.1 g.1.2
    (ord_mem g.1.1 high.height.2.1) (.inr high.height.2.1) rj).1
  have l := bound.2 _ _ _ _ _ _ _ f.2 au bu pa
  have h := bound.2 _ _ _ _ _ _ _ g.2 ax bx pb
  exact ⟨fun yes y yr => (h _ (rx _ yr)).mpr (eq.mp (fun z zk =>
    (l _ (ku _ zk)).mp (yes z zk)) y yr),fun yes y yk => (l _ (ku _ yk)).mpr
      (eq.mpr (fun z zr => (h _ (rx _ zr)).mp (yes z zr)) y yk)⟩

end IU13B2.Dyadic.InternalTree.Loom
