import IU4101FusionAlphabet
import IU4101CanonicalBottomMatches

open IU4101CanonicalRawPoint IU4101CanonicalBottomMatches IU4101CanonicalBottomBank
open IU4101BottomBoard IU4101BottomRecords IU4101ZeroPrefix IU4101OrdinalAlphabet IU4101PhysicalEdgeRows
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101ClosedShapeCode
open IU4101MatchingCertificate IU4101TypedGuardTests IU4101SignedBasis IU4101FiniteBasis
open IU4101CoreRequestSequence IU4101ActualRankQueries IU4101NumericBorel IU4102.Native Classical
noncomputable section
namespace IU4101Fusion
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 13000

variable {P : RawPlan M} {Pool K L W T B C E d t z : M.obj}

theorem bottom_read (raw : IU311Internal.Raw M Pool K) (table : Real M)
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    (za : M.mem z P.a) (j : N M) :
    read M (read M (output P Pool L W T B C E d table) z) j.v =
      bottomDatum (canonicalBoard Pool z d) j := by
  rw [actual_bottom_field raw table trees zz allocated za]
  exact read_old (bottom_roster_actual (canonicalBoard Pool z d)).1
    ((bottom_roster_actual _).2 j)

theorem payload_coverage (raw : IU311Internal.Raw M Pool K) (v : M.obj) :
    outputRange Pool z d v ↔ ∃ j : N M, read M (canonicalBoard Pool z d) (S j).v = v := by
  rw [show outputRange Pool z d v ↔ PrintedRecord Pool z d v from output_range Pool z d v,
    ← (exact_values (z:=z) (D:=d) raw).2 v]
  exact exists_congr (fun i => by rw [(canonical_board_exact raw).2])

theorem canonical_roster (raw : IU311Internal.Raw M Pool K) (table : Real M)
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    (za : M.mem z P.a) :
    SameRoster z (output P Pool L W T B C E d table) (output P Pool L W T B C E t table) ↔
      ∀ v, outputRange Pool z d v ↔ outputRange Pool z t v := by
  let f := fun y => output P Pool L W T B C E y table
  have get (y : M.obj) (j : N M) :
      read M (read M (f y) z) j.v = bottomDatum (canonicalBoard Pool z y) j :=
    bottom_read raw table trees zz allocated za j
  have fromRow {x y : M.obj} (h : ∀ v, RosterRange z (f x) v → RosterRange z (f y) v)
      (v : M.obj) (p : outputRange Pool z x v) : outputRange Pool z y v := by
    obtain ⟨i,rfl⟩ := (payload_coverage raw _).mp p
    obtain ⟨j,eq⟩ := h _ ⟨i,rfl⟩
    rw [get,get] at eq
    exact (payload_coverage raw _).mpr ⟨j,(equal_board_payload
      (canonical_board_exact raw).1 (canonical_board_exact raw).1 eq).symm⟩
  have toRow {x y : M.obj} (h : ∀ v, outputRange Pool z x v → outputRange Pool z y v)
      (v : M.obj) (p : RosterRange z (f x) v) : RosterRange z (f y) v := by
    obtain ⟨i,rfl⟩ := p
    obtain ⟨j,eq⟩ := (payload_coverage raw _).mp (h _ ((payload_coverage raw _).mpr ⟨i,rfl⟩))
    refine ⟨j,?_⟩
    rw [get,get]
    unfold bottomDatum
    rw [eq]
  exact ⟨fun h v => ⟨fromRow (fun a => (h a).mp) v,fromRow (fun a => (h a).mpr) v⟩,
    fun h v => ⟨toRow (fun a => (h a).mp) v,toRow (fun a => (h a).mpr) v⟩⟩

/-- The source here is precisely the all-height canonical point, with
the raw bottom comparison proved by its actual first-occurrence bank. -/
theorem canonical_zero {Q A₀ G K' Z F J Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K' Z P.X B F J Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q)
    (raw : IU311Internal.Raw M Pool K) (table : Real M)
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    (za : M.mem z P.a) (hd : M.mem d P.X) (ht : M.mem t P.X) :
    IU4102.rel J z d t ↔ IU4102.rel J z (output P Pool L W T B C E d table)
      (output P Pool L W T B C E t table) := by
  have eq := IU4103.emptyEq P.H zz M.empty_spec
  subst z
  obtain ⟨Y',setY⟩ := IU4101.rowSet tw.1 (.inl za)
  have hy (x : M.obj) := (setY x).trans (IU4101TargetRows.zeroRow M tw (.inl za) x)
  have rel {x y : M.obj} (hx : M.mem x P.X) (hy : M.mem y P.X) :
      IU4102.rel J M.empty x y ↔ SameRoster M.empty x y :=
    (diagram.atRank _ x y za).trans (Iff.trans ⟨fun h => h.2.2,fun h => ⟨hx,hy,h⟩⟩
      (genuine_evaluated_zero tw za zz diagram.family
        (fun u v h => ((diagram.eval u v).mp h).2) hx hy))
  rw [rel hd ht,rel (output_in_model raw table trees zz allocated)
    (output_in_model raw table trees zz allocated),canonical_roster raw table trees zz allocated za]
  exact (letters_iff_same_roster P hy za zz hd ht).symm.trans (same_range_iff_same_letters raw).symm

end IU4101Fusion
