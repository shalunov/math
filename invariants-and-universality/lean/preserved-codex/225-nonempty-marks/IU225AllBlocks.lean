import IU225BlockCapture

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU225.BlockObservation
open IU225 IU225.AEToFull
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6100

/-- Precisely the numerical blocks, no extra labels from the raw
    parameter object. -/
def nativeBlocks (A : ListCode M) := IU225.collect M (Has A.dom)

theorem native_blocks (A : ListCode M) (p : M.obj) :
    M.mem p (nativeBlocks A) ↔ M.mem p M.omega ∧ Has A.dom (asN M p) := by
  obtain ⟨b,h⟩ := sep M.omega (p:=fun x => Has A.dom (asN M x)) (by unfold Has; fd)
  unfold nativeBlocks IU225.collect
  rw [pick_spec (p:=fun b => ∀ x, M.mem x b ↔ M.mem x M.omega ∧ Has A.dom (asN M x))
    h (fun z hz => M.ext z b fun x => (hz x).trans (h x).symm)]
  exact h p

theorem block_mem (A : ListCode M) {q : N M} (hq : Has A.dom q) :
    M.mem q.v (nativeBlocks A) :=
  (native_blocks A q.v).mpr ⟨q.ok,by simpa only [asN_v] using hq⟩

theorem blocks_countable (A : ListCode M) : IU222FO.CountableIn M (nativeBlocks A) :=
  IU222FO.countable_sub (IU222FO.countable_omega M) (fun q h => ((native_blocks A q).mp h).1)

theorem blockMapV {Γ : Type u} {C : Ctx M Γ} (A B : ListCode M) (F : M.obj)
    {q : Γ → N M} (hq : Num C q) : V C (fun t => blockMap A B F (q t)) := by
  unfold blockMap IU222FO.array
  apply V.pick (V.const _)
  unfold IU222FO.ArrayOf
  apply D.all
  apply D.iff ((V.last C.up).mem (V.last C).up)
  apply D.ex
  let b := V.last C.up.up
  exact (b.mem (V.const (arraySpace M))).and
    ((V.last C.up).up.eq
      (b.ord (blockV B hq.up.up.up ((V.const F).rd (orbitV A b)))))

def blockFamily (A B : ListCode M) (F : M.obj) :=
  IU222FO.array M (nativeBlocks B) (fun q => blockMap A B F (asN M q))

theorem block_family_read (A B : ListCode M) (F : M.obj) {q : M.obj}
    (hq : M.mem q (nativeBlocks B)) :
    read M (blockFamily A B F) q = blockMap A B F (asN M q) :=
  IU222FO.array_read (IU222FO.array_spec (blockMapV A B F (Num.norm (V.root M)))) hq

/-- A single internal object codes the finite outputs of the Arrow for
    all target blocks, not separate uncoded choices of observations. -/
theorem block_family_input {A B : ListCode M} {F : M.obj} (f : Arrow A B F) :
    IU222FO.FamilyInput M (nativeSites A) (nativeBlocks B) (blockFamily A B F) := by
  intro q hq
  rw [block_family_read A B F hq]
  exact blockMap_finite f ((native_blocks B q).mp hq).2

/-- All block maps have the actual fixed source-support partition on
    one conull array event. The only shared unresolved mathematical
    input left here is genuine in-model FiniteSlices. -/
theorem block_family_support {A B : ListCode M} {F : M.obj} (ad : AD M)
    (f : Arrow A B F) (s : IU222FO.FiniteSlices M) :
    IU222FO.Decomposition M (nativeSites A) (nativeBlocks B) (nativeBases A)
      (blockFamily A B F) := by
  let c : IU222FO.CountableIn M (nativeSites A) := ⟨nativeNumbering A,native_numbered A⟩
  exact IU222FO.unordered_of_inputs (IU222FO.fair_facts_of_ad M ad) s
    (IU223FO.Lists.capture_of_ad ad c) c (blocks_countable B) (nativeBases A)
    (block_family_input f)

end IU225.BlockObservation
