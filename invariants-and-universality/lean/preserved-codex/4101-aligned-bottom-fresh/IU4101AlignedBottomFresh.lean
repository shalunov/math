import IU4101CanonicalBottomBank
import IU4101LookupBank
import IU4101FiniteTreeExtension

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101BottomWords IU4101BottomRecords IU4101CanonicalBottomBank IU4101SingleMatching
open IU4101LookupBank IU4101FiniteTreeExtension IU4102.Native Classical
noncomputable section
namespace IU4101AlignedBottomFresh
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 100000000
set_option maxRecDepth 19000

def seen (Pool z D : M.obj) (w j : N M) :=
  lo (codeAt Pool z D (hi (lo (look w j))))

def bottomCap (Pool z D : M.obj) (w : N M) :=
  stack (seen Pool z D w) (lo w)

theorem seen_code {Pool z D : Γ → M.obj} {w j : Γ → N M}
    (dPool : V A Pool) (dz : V A z) (dD : V A D) (dw : Num A w) (dj : Num A j) :
    Num A (fun t => seen (Pool t) (z t) (D t) (w t) (j t)) :=
  (code_at_code dPool dz dD ((dw.look dj).lo.hi)).lo

/-- The actual canonical value enumeration returns a source slot
for every printed nonempty base record. Choosing its pool label
above the whole old finite bound guarantees the source slot really
is new, without treating the pool label as a physical slot. -/
theorem fresh_value_slot {Pool K z D : M.obj} (raw : IU311Internal.Raw M Pool K)
    {w r m n : N M} {word : M.obj} (gw : Word n word)
    (named : ∀ i, M.mem i n.v → letters z D (read M word i))
    (fresh : bottomCap Pool z D w < m) :
    ∃ k : N M, valueAt Pool z D k = payload Pool m n word ∧
      ¬ SourceUsed w (cp r k) := by
  obtain ⟨k,eq⟩ := ((exact_values (z:=z) (D:=D) raw).2 (payload Pool m n word)).mpr
    ⟨m,n,word,gw,named,rfl⟩
  let q := codeAt Pool z D k
  have qq : valueAt Pool z D k = payload Pool (lo q) (lo (hi q)) (wordAt z D (hi q)) := rfl
  have qW := (word_at_is_word z D (hi q)).1
  have ml : m = lo q := (payload_readback raw gw qW (eq.symm.trans qq)).1
  refine ⟨k,eq,?_⟩
  rintro ⟨t,j,jw,hit⟩
  have e := stack_traces_bound (graph_exists (seen_code (V.const Pool) (V.const z) (V.const D)
    (Num.const w) (Num.norm (V.root M)))) jw
  change seen Pool z D w j ≤ bottomCap Pool z D w at e
  rw [seen,hit,lo_cp,hi_cp,← ml] at e
  exact nlt e fresh

end IU4101AlignedBottomFresh
