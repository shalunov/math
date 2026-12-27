import IU4101CanonicalObservations

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101PhysicalEdgeRows IU4101OrdinalAlphabet IU4101CanonicalRawPoint
open IU4101CanonicalLimitRoster IU4101LimitLocation IU4102.Native Classical
noncomputable section
namespace IU4101CanonicalPaths
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 80000000
set_option maxRecDepth 17000

/-- Every actual original canonical limit slot reads its genuine
first-occurrence branch, with no duplicates at the same limit rank.
This is a raw diagram property, not a supplied roster claim. -/
theorem canonical_limit_paths {P : RawPlan M} {Pool K L W T B C E D z i : M.obj}
    (raw : IU311Internal.Raw M Pool K) (table : Real M)
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    (ia : M.mem i P.a) (li : IU4102.lim i) :
    let x := output P Pool L W T B C E D table
    (∀ j : N M, rawPath i x j = rankedBranch P L W B C E D (rankIndex P i) j) ∧
    ∀ j k : N M, rawPath i x j = rawPath i x k → j = k := by
  have ep := actual_endpoints (D:=D) (B:=B) (C:=C) (E:=E) raw trees zz allocated
  obtain ⟨_,_,zlim,_⟩ := actual_generated_raw (P:=P) T B C E D _ _ _ _ table ep
  have h : read M (output P Pool L W T B C E D table) i =
      read M (limitFamily P L W B C E D) i := zlim i ia li
  obtain ⟨g,e⟩ := built_graph (limitDomain P) (P:=fun _ => True)
    (limit_row_code P L W B C E (V.const D) (rank_index_code P (V.root M))) (fun _ _ => trivial)
  have mi : M.mem i (limitDomain P) :=
    (IU311Internal.mem_cut _ (IU4101RawCoordinates.limit_code (V.root M)) i).mpr ⟨ia,li⟩
  have zin : read M (limitFamily P L W B C E D) i =
      limitRow P L W B C E D (rankIndex P i) := read_old g ((e i _).mpr ⟨mi,rfl⟩)
  obtain ⟨val,ar⟩ := rank_index_actual ia
  obtain ⟨g,inj,r,_⟩ := limit_roster_actual (B:=B) (C:=C) (E:=E) (D:=D) trees zz allocated ar (val.symm ▸ li)
  refine ⟨fun j => ?_,fun j k same => ?_⟩
  · unfold rawPath
    rw [h,zin]
    exact r j
  · unfold rawPath at same
    rw [h,zin] at same
    have u := legal_read_old g j.ok
    have v := legal_read_old g k.ok
    exact N.ext (inj _ _ _ u (same.symm ▸ v))

end IU4101CanonicalPaths
