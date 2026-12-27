import IU4101RequestedAncestors

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101ActualAddressDepth IU4101LimitLocation IU4101LimitMarkerDigits
open IU4101PhysicalEdgeRows IU4101OrdinalAlphabet IU4101PhysicalConeAction IU4101SubtreeWordSwap IU4101ConeSupport
open IU4101PhysicalPacketRoster IU4101TwoSortStage IU4101RequestedAncestors IU4102.Native Classical
noncomputable section
namespace IU4101AllDemandAncestors
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 150000000
set_option maxRecDepth 28000

theorem line_entry {P : RawPlan M} {L W : M.obj}
    (trees : AddressTrees M.omega P.a L W) {v j : N M} (av : active P (lo v))
    (jL : j < lo (line P L W v)) :
    let r := rank P.I (lo v)
    let p := look (line P L W v) j
    active P (lo p) ∧ (p = v ∨
      ∃ u : M.obj, M.mem u P.a ∧ IU4102.rel L u j.v (rank P.I (lo p)) ∧
        DescendsThrough L W u (rank P.I (lo p)) j (hi p) r (hi v)) := by
  let r := rank P.I (lo v)
  let d := depth P.a L r
  have jt : j < S d := by simpa only [line,snoc_len,lo_tab,d,r] using jL
  rcases ltS.mp jt with same|before
  · subst j
    have e : look (line P L W v) d = v := by
      unfold line
      exact (show lo (tab (depth P.a L (rank P.I (lo v))) (ancestor P L W v)) = d from lo_tab _ _) ▸ snoc_read_last _ _
    change active P (lo (look (line P L W v) d)) ∧ _
    exact ⟨e.symm ▸ av,.inl e⟩
  · have ex : ∃ u : M.obj, Owns P.a L r u := by
      by_cases h : ∃ u : M.obj, Owns P.a L r u
      · exact h
      · have un : ¬ ∃ n, atDepth P.a L r n := by
          rintro ⟨n,u,ua,di⟩
          exact h ⟨u,ua,n,di⟩
        have un' : ¬ ∃ x : N M, atDepth P.a L r x ∧ ∀ y : N M, atDepth P.a L r y → y = x :=
          fun ⟨x,a,_⟩ => un ⟨x,a⟩
        have dz : d = 0 := by unfold d depth pick; rw [dite_eq_right un']
        rw [dz] at before
        exact (nlt (IU4101MarkerSpine.zero_le j) before).elim
    obtain ⟨u,ua,h,hr⟩ := ex
    have dh : d = h := depth_read trees ua hr
    have hj : j < h := dh ▸ before
    obtain ⟨f0,uf0,_⟩ := (show ∃ f0, IU4102.val L u f0 ∧ IU4102.val f0 h.v r from hr)
    have li := IU4103.typed trees.ladders.1 uf0
    obtain ⟨i,ii⟩ := (trees.spaced.omegaSlots u ua li.1.2 j.v).mpr j.ok
    have ia := trees.height.1 _ ua _ (ladderRankBelow trees.ladders ii)
    obtain ⟨eq,ari⟩ := rank_index_actual ia
    obtain ⟨f,rf,fg,_,_⟩ := trees.words.slots u j.v i (S j).v ua ii (IU4101FrozenAncestors.original_succ j)
    have gp := (slot_word_read trees ua hr (hi v)).1
    have cut := initial_read gp (show S j ≤ S h from le_of_lt (IU4101ParentWordLift.succ_lt_succ hj))
    have g := legal_read_old fg cut.1
    let k : N M := ⟨read M f (initial (slotWord W r (hi v)) (S j)),(IU4103.typed fg g).2⟩
    have er : ownerRung P L v j = i := by
      unfold ownerRung
      rw [owner_read trees ua hr,rung_read trees.ladders ii]
    have ep : look (line P L W v) j = cp (rankIndex P i) k := by
      rw [line_at P L W before,ancestor,er,word_bank_read trees.words rf]
      change cp _ (asN M k.v) = _
      rw [asN_v]
    change active P (lo (look (line P L W v) j)) ∧ _
    rw [ep,lo_cp,hi_cp,eq]
    refine ⟨ari,.inr ⟨u,ua,ii,h,hr,le_of_lt hj,?_⟩⟩
    rw [word_bank_read trees.words rf]
    exact g

theorem descendants_trans {P : RawPlan M} {L W : M.obj}
    (trees : AddressTrees M.omega P.a L W) {u v i t h : M.obj}
    (ua : M.mem u P.a) (va : M.mem v P.a) {j n k b l : N M}
    (uj : IU4102.rel L u j.v t) (vn : IU4102.rel L v n.v h)
    (above : DescendsThrough L W u t j b i k)
    (below : DescendsThrough L W v h n l t b) :
    DescendsThrough L W v h n l i k := by
  obtain ⟨d,di,jd,p⟩ := above
  obtain ⟨e,et,ne,q⟩ := below
  obtain ⟨uv,je⟩ := trees.spaced.noOverlap u v j.v e.v t ua va uj et
  subst v
  have e' : j = e := N.ext je
  subst e
  have gp := (slot_word_read trees ua di k).1
  have jp := (slot_word_read trees ua uj b).2
  have fit := trees.words.slots u j.v t (S j).v ua uj (IU4101FrozenAncestors.original_succ j)
  obtain ⟨f,gf,_,_,inj⟩ := fit
  rw [word_bank_read trees.words gf] at p jp
  have id : slotWord W t b = initial (slotWord W i k) (S j) :=
    inj _ _ _ jp p
  rw [id,nested_initial P.H gp (jd.elim (fun e => .inl (congrArg S e)) (fun a => .inr (IU4101ParentWordLift.succ_lt_succ a)))
    (ne.elim (fun e => .inl (congrArg S e)) (fun a => .inr (IU4101ParentWordLift.succ_lt_succ a)))] at q
  exact ⟨d,di,ll ne jd,q⟩

/-- Every ancestor of any entry of a single real target line
occurs in that same line; thus no iterative closure conjecture
about arbitrary height is needed. -/
theorem line_closed {P : RawPlan M} {L W : M.obj}
    (trees : AddressTrees M.omega P.a L W) {v j : N M} (av : active P (lo v))
    (jL : j < lo (line P L W v))
    {u : M.obj} (ua : M.mem u P.a) {n h b : N M}
    (ah : active P h) (nh : IU4102.rel L u n.v (rank P.I h))
    (desc : DescendsThrough L W u (rank P.I h) n b
      (rank P.I (lo (look (line P L W v) j))) (hi (look (line P L W v) j))) :
    ∃ m : N M, m < lo (line P L W v) ∧ look (line P L W v) m = cp h b := by
  rcases (line_entry trees av jL).2 with e|⟨v',vA,vt,above⟩
  · rw [e] at desc
    exact contains_ancestors trees av ua ah nh desc
  · exact contains_ancestors trees av ua ah nh (descendants_trans trees vA ua vt nh above desc)

end IU4101AllDemandAncestors
