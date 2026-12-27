import IU4101CanonicalObservations
import IU4101MovedCoordinate
import IU4101RectangleGuard

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101BottomBoard IU4101PhysicalTopology
open IU4101RawPayload IU4101CanonicalRawPoint IU4101CanonicalBottomBank IU4101CanonicalObservations
open IU4101PhysicalEdgeRows IU4101OrdinalAlphabet IU4101MovedCoordinate IU4101BottomWords
open IU4101FiniteBasis IU4101RectangleGuard IU4102.Native Classical
noncomputable section
namespace IU4101CanonicalBottomMatches
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 150000000
set_option maxRecDepth 27000

/-- The physical board map is actually onto the same raw carrier;
its zero payload is the identical bottom row field, not a copy or
auxiliary collection of separately chosen reals. -/
theorem original_board {P : RawPlan M} {B G c z v : M.obj}
    (chart : Chart P.X B G c) (za : M.mem z P.a) (zz : IU4102.void z)
    (vv : M.mem v P.X) :
    ∃ b, goodBoard G b ∧ physicalBoard P.a z c b = v ∧
      bottomRoster b = read M v z := by
  let raw := (P.raw _).mp vv
  let g := legal_read_old raw.family za
  have f := raw.base _ _ g zz
  obtain ⟨p,dp⟩ := IU4103.total chart.graph vv
  have pp := chart.real _ (IU4103.typed chart.graph dp).2
  obtain ⟨gb,round⟩ := physical_board_assemble P.H chart dp pp f
  rw [patch_id P.H raw] at round
  exact ⟨_,gb,round,decode_assembled P.H f pp⟩

theorem actual_bottom_field {P : RawPlan M} {Pool K L W T B C E D z : M.obj}
    (raw : IU311Internal.Raw M Pool K) (table : Real M)
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    (iz : M.mem z P.a) :
    read M (output P Pool L W T B C E D table) z = zeroPayload Pool z D := by
  have ep := actual_endpoints (D:=D) (B:=B) (C:=C) (E:=E) raw trees zz allocated
  obtain ⟨_,zb,_,_⟩ := actual_generated_raw (P:=P) T B C E D _ _ _ _ table ep
  obtain ⟨g,e⟩ := built_graph (zeroDomain P) (P:=fun _ => True)
    (zero_payload_code (V.const Pool) (V.root M) (V.const D)) (fun _ _ => trivial)
  have mz : M.mem z (zeroDomain P) :=
    (IU311Internal.mem_cut _ (IU4101RawCoordinates.zero_code (V.root M)) z).mpr ⟨iz,zz⟩
  exact (zb z iz zz).trans (read_old g ((e z _).mpr ⟨mz,rfl⟩))

/-- The raw bottom datum injectively reads the entire real payload
at its positive board position; no comparison is restricted to a
finite bit prefix. -/
theorem equal_board_payload {b e : M.obj} {j k : N M}
    (bb : IU311Internal.ArrayOn M M.omega b) (eb : IU311Internal.ArrayOn M M.omega e)
    (same : bottomDatum b j = bottomDatum e k) :
    read M b (S j).v = read M e (S k).v := by
  let x : Real M := ⟨read M b (S j).v,(M.power_spec _ _).mp (bb.2 _ (S j).ok)⟩
  let y : Real M := ⟨read M e (S k).v,(M.power_spec _ _).mp (eb.2 _ (S k).ok)⟩
  have ex := show view M (read M b (S j).v) = x from view_eq x
  have ey := show view M (read M e (S k).v) = y from view_eq y
  change x.v = y.v
  apply congrArg Real.v
  apply Real.by_bit
  intro n
  have h := (bottom_datum_read b j n (bit x n).v).mpr (by rw [ex])
  rw [same] at h
  exact N.ext (by simpa only [ey] using (bottom_datum_read e k n (bit x n).v).mp h)

theorem actual_old_bottom_value
    {P : RawPlan M} {Pool K L W T B C E D z U v b : M.obj}
    (raw : IU311Internal.Raw M Pool K) (table : Real M)
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    (iz : M.mem z P.a)
    (hx : M.mem (output P Pool L W T B C E D table) P.X) (vv : M.mem v P.X)
    (act : TreeAction M.omega P.a L W U)
    (move : MovedDiagram M.omega P.a L W U (output P Pool L W T B C E D table) v)
    (bb : IU311Internal.ArrayOn M M.omega b) (br : bottomRoster b = read M v z)
    {k l : N M} (rel : IU4102.rel U z k.v l.v) :
    read M b (S l).v = valueAt Pool z D k := by
  let x := output P Pool L W T B C E D table
  let bx := canonicalBoard Pool z D
  obtain ⟨f,g,p,q,df,dg,kp,lq,cell⟩ := moved_entry_actual act hx vv move rel
  have e : q = p := by
    rcases cell with h|⟨i,zi,_⟩|li
    · exact h.2
    · exact (zz i (IU4103.succMem zi)).elim
    · exact (li.1.1 zz).elim
  have fg := read_old ((P.raw _).mp hx).family df
  have gg := read_old ((P.raw _).mp vv).family dg
  have h₁ := (bottom_roster_actual bx).2 k
  have h₂ := (bottom_roster_actual b).2 l
  have fb : bottomRoster bx = f := (actual_bottom_field raw table trees zz allocated iz).symm.trans fg
  have gb := br.trans gg
  rw [fb] at h₁
  rw [gb] at h₂
  have hd₁ := IU4103.unique (((P.raw _).mp hx).base _ _ df zz) kp h₁
  have hd₂ := IU4103.unique (((P.raw _).mp vv).base _ _ dg zz) lq h₂
  obtain ⟨xb,xv⟩ := canonical_board_exact (z:=z) (D:=D) raw
  exact (equal_board_payload bb xb (hd₂.symm.trans (e.trans hd₁))).trans (xv k)

end IU4101CanonicalBottomMatches
