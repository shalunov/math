import IU4101PhysicalPacketRoster
import IU4101TemporaryTreeCompletion
import IU4101FrozenAncestors

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101ActualAddressDepth IU4101LimitLocation IU4101LimitMarkerDigits
open IU4101OrdinalAlphabet IU4101PhysicalConeAction IU4101SubtreeWordSwap IU4101ConeSupport IU4101PhysicalPacketRoster IU4101TwoSortStage
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4102.Native Classical
noncomputable section
namespace IU4101RequestedAncestors
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 130000000
set_option maxRecDepth 26000

def ownerRung (P : RawPlan M) (L : M.obj) (v n : N M) :=
  rung L (owner P.a L (rank P.I (lo v))) n

def ancestor (P : RawPlan M) (L W : M.obj) (v n : N M) :=
  cp (rankIndex P (ownerRung P L v n))
    (asN M (read M (wordBank W (ownerRung P L v n))
      (initial (slotWord W (rank P.I (lo v)) (hi v)) (S n))))

theorem owner_rung_code (P : RawPlan M) (L : M.obj) {v n : Γ → N M} (dv : Num A v) (dn : Num A n) :
    V A (fun t => ownerRung P L (v t) (n t)) :=
  ((V.const L).rd (owner_code P.a L (rank_code (V.const P.I) dv.lo))).rd dn.v

theorem ancestor_code (P : RawPlan M) (L W : M.obj) {v n : Γ → N M} (dv : Num A v) (dn : Num A n) :
    Num A (fun t => ancestor P L W (v t) (n t)) :=
  let u := owner_rung_code P L dv dn
  let word := slot_word_code W (rank_code (V.const P.I) dv.lo) dv.hi
  (rank_index_code P u).cp (Num.norm ((word_bank_code W u).rd (IU4101SubtreeWordSwap.initial_code word dn.s)))

def line (P : RawPlan M) (L W : M.obj) (v : N M) :=
  snoc (tab (depth P.a L (rank P.I (lo v))) (ancestor P L W v)) v

theorem line_code (P : RawPlan M) (L W : M.obj) {v : Γ → N M} (dv : Num A v) :
    Num A (fun t => line P L W (v t)) :=
  snoc_code ((depth_code P.a L (rank_code (V.const P.I) dv.lo)).tab
    (ancestor_code P L W dv.up (Num.norm (V.last A)))) dv

theorem line_at (P : RawPlan M) (L W : M.obj) {v n : N M}
    (h : n < depth P.a L (rank P.I (lo v))) :
    look (line P L W v) n = ancestor P L W v n := by
  unfold line
  rw [snoc_read_old _ _ (by rwa [lo_tab])]
  exact look_tab (graph_exists (ancestor_code P L W (Num.const v) (Num.norm (V.root M)))) h

/-- Every syntactically requested target slot has its own internally
finite ancestor list on the original addressed forest, including
the endpoint. This is an actual numeric code, not an abstract
assumption that an ancestor-closed request can be supplied. -/
theorem contains_ancestors {P : RawPlan M} {L W : M.obj}
    (trees : AddressTrees M.omega P.a L W) {v : N M} (av : active P (lo v)) {u : M.obj} (ua : M.mem u P.a)
    {n h b : N M} (ah : active P h) (nh : IU4102.rel L u n.v (rank P.I h))
    (desc : DescendsThrough L W u (rank P.I h) n b (rank P.I (lo v)) (hi v)) :
    ∃ j : N M, j < lo (line P L W v) ∧ look (line P L W v) j = cp h b := by
  rcases descend_cases trees ua nh desc with lt|⟨e,ee⟩
  · obtain ⟨d,di,nd,star⟩ := desc
    have rv : ownerRung P L v n = rank P.I h := by
      unfold ownerRung
      rw [owner_read trees ua di,rung_read trees.ladders nh]
    have av : ancestor P L W v n = cp h b := by
      unfold ancestor
      rw [rv,rank_index_read ah]
      obtain ⟨f,e,g,_,_⟩ := trees.words.slots u n.v (rank P.I h) (S n).v ua nh (IU4101FrozenAncestors.original_succ n)
      rw [word_bank_read trees.words e] at star ⊢
      rw [read_old g star,asN_v]
    refine ⟨n,?_,(line_at P L W lt).trans av⟩
    simp only [line,snoc_len,lo_tab]
    exact IU823FO.trans lt (next _)
  · have eh : lo v = h := N.ext (IU4103.unique P.index (e ▸ av) ah)
    let w := tab (depth P.a L (rank P.I (lo v))) (ancestor P L W v)
    refine ⟨lo w,?_,?_⟩
    · change lo w < lo (snoc w v)
      rw [snoc_len]
      exact next _
    · change look (snoc w v) (lo w) = cp h b
      rw [snoc_read_last]
      exact (IU4101DenseMixed.pair_split v).symm.trans (by rw [eh,ee])

end IU4101RequestedAncestors
