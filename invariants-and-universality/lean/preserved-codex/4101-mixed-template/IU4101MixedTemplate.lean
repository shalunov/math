import IU4101CanonicalDemandTransfer
import IU4101ActualMixedChild

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101OrdinalAlphabet IU4101ActualRankQueries IU4101PhysicalPacketRoster IU4101PhysicalMainWindow
open IU4101PhysicalLabelWord IU4101PhysicalRecordRestriction IU4101RenderedRestrictionWords IU4101PhysicalCandidate
open IU4101SuccessorRecords IU4101OrdinalRecordRoster IU4101UpperFieldRoster IU4101UpperSemanticPlacement
open IU4101LowerFamilyPlacement IU4101MixedPhysicalPlacement IU4101PhysicalLookupJoin IU4101RankLabelledDemands
open IU4101CanonicalDemandTransfer IU4101ActualSuccessorNOR IU4102.Native Classical
noncomputable section
namespace IU4101MixedTemplate
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 100000000
set_option maxRecDepth 22000

theorem mixed_template {P : RawPlan M} {L C E Q W T A₀ G K M' B F' SS Y p D : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (dx : M.mem D P.X) {s r t : N M}
    (sa : active P s) (ra : active P r) (ta : active P t)
    (sr : IU4102.succ (rank P.I s) (rank P.I r)) (rt : IU4102.succ (rank P.I r) (rank P.I t))
    (pZ : IU4102.val T (rank P.I t) (plane P T t))
    (q l h b c : N M) (qRank : sRank q = s) (qNewRank : rRank q = r)
    (low : ∀ i j : N M, i < lo l → j < lo l → i ≠ j → lab l i = lab l j →
      ∃ k : N M, k < lo (word l i) ∧ k < lo (word l j) ∧
        symbolAt P B C E D s (look (word l i) k) ≠ symbolAt P B C E D s (look (word l j) k))
    (hs : ∀ i : N M, i < lo h → sRank (look h i) = r)
    (hr : ∀ i : N M, i < lo h → rRank (look h i) = t)
    (high : ∀ i j : N M, i < lo h → j < lo h → i ≠ j →
      ¬ SemanticRecord P B C E D (look h i) (look h j)) :
    ∃ x : N M, First P B C E D s r x ∧
      Separated (physicalDemands P T B C E D
        (IU4101PhysicalPacketRoster.packet s r (parentPart q) x) (requests l h b c)) := by
  let orig := setMain q (completeTestWord P T B C E D r t h)
  let a := preCandidate P T B C E D r t q l h
  have os : sRank orig = s := (set_main_exact _ _).1.trans qRank
  have o := actual_lower_family_separation (T:=T) (B:=B) (C:=C) (E:=E) (D:=D)
    (q:=orig) (os.symm ▸ sa) l (by simpa only [os] using low)
  have present : ∀ k, Hits (completeTestWord P T B C E D r t h) k → Hits (physicalWord P a) k :=
    fun k p => upper_tests_in_candidate P T B C E D r t q l h p
  have pairwise (i j : N M) (iH : i < lo h) (jH : j < lo h) (ij : i ≠ j) :
      IU4101PhysicalRecordRestriction.restriction P T B C E D (withTests (look h i) (physicalWord P a)) ≠
        IU4101PhysicalRecordRestriction.restriction P T B C E D (withTests (look h j) (physicalWord P a)) :=
    fun eq => high i j iH jH ij
      (physical_upper_reflects diagram tw lad ha dx ra ta rt pZ iH jH (hs i iH) (hs j jH)
        (hr i iH) (hr j jH) present eq)
  have sep := mixed_rows_separated T B C E D a l h b c o.2 pairwise
  have ps : sRank a = s := (set_triples_read orig _).1.trans os
  have pr : rRank a = r :=
    (set_triples_read orig _).2.1.trans ((set_main_exact q _).2.1.trans qNewRank)
  have par : parentPart a = parentPart q :=
    (set_triples_read orig _).2.2.2.1.trans (set_main_exact q _).2.2.2.1
  have known := realized_legal (q:=a) o.1
  have upper (j : N M) (jw : j < lo (requests l h b c)) (nz : side (look (requests l h b c) j) ≠ 0) :
      sRank (observed (look (requests l h b c) j)) = rRank a ∧
        active P (rRank (observed (look (requests l h b c) j))) ∧
        IU4102.succ (rank P.I (sRank (observed (look (requests l h b c) j))))
          (rank P.I (rRank (observed (look (requests l h b c) j)))) := by
    have wlen : j < plus (lo l) (lo h) := request_len l h b c ▸ jw
    rcases IU823FO.split_sum (lo l) (lo h) j wlen with below|⟨k,kh,jk⟩
    · exfalso
      apply nz
      rw [reads_left l h b c below]
      simp only [lowerRow,side,lo_cp]
    · rw [jk,reads_right l h b c kh]
      simp only [upperRow,observed,lo_cp,hi_cp,hs k kh,hr k kh,pr]
      exact ⟨trivial,ta,rt⟩
  obtain ⟨x,f,_,inv⟩ := actual_canonical_template (T:=T) (ps.symm ▸ sa) (pr.symm ▸ ra)
    (ps.symm ▸ pr.symm ▸ sr) known (requests l h b c) upper
  rw [ps,pr] at f
  rw [ps,pr,par] at inv
  exact ⟨x,f,inv.symm ▸ sep⟩

end IU4101MixedTemplate
