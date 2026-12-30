import SharpActualEMFront
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V} {J : V.obj → Prop}
  {B U γ i n s t C E S a b c p g h : V.obj}

/-- Keep a prescribed rank-minimal root. The discrepancy argument
of SharpActualEMTupleFailure is applied to that root and selects the
actual least failed trial in the very same truth table. -/
theorem sharp_actual_em_ranked_selector {u Q : V.obj}
    (cut : sharpEMCutFrame V B u U Q C E S) {X I R L : V.obj}
    (reader : SharpEMReads G U B E X I S R L)
    (og : V.Ordinal γ) (bg : V.sub B γ)
    (ord : ∀ j, J j → V.Ordinal j ∧ V.mem γ j)
    (ji : J i) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V U J i n s) (lt : sharpEMFrameLater V U J i n t)
    (pc : V.mem p G.C) (gm : V.Map g V.omega U) (hm : V.Map h V.omega U)
    (gh : ∀ r, V.mem r V.omega → sharpEMFrameVaries V B i n s t (V.app g r) (V.app h r))
    (before : ∀ q u v, V.mem q G.C → V.mem (V.app G.K q) (V.app G.K p) →
      V.Map u V.omega U → V.Map v V.omega U →
      (∀ r, V.mem r V.omega → sharpEMFrameVaries V B i n s t (V.app u r) (V.app v r)) →
      (V.atPair S q u ↔ V.atPair S q v))
    (yes : V.atPair S p g) (no : ¬ V.atPair S p h) :
    ∃ d y, SharpEMTupleFailure G B U i n s t E S p d g h y ∧
      sharpEMLeastFailure V U Q S d h y := by
  have notClause := fun q => no ((reader.step _ _ pc hm).mpr q)
  rcases (reader.step _ _ pc gm).mp yes with atom|⟨d,e,dc,ec,l,r,imp⟩|⟨tag,all⟩
  · have eq := sharp_actual_em_frame_atoms og bg ord ji nw ls lt gm hm gh
      G.EL G.ER G.ML G.MR G.Mk p
    exact (notClause (.inl (eq.mp atom))).elim
  · have left := before _ _ _ dc (G.decrease _ _ pc dc (.inl l)) gm hm gh
    have right := before _ _ _ ec (G.decrease _ _ pc ec (.inr (.inl r))) gm hm gh
    exact (notClause (.inr (.inl ⟨d,e,dc,ec,l,r,(imp_congr left right).mp imp⟩))).elim
  · have named (e z : V.obj) (ec : V.mem e G.C) (pe : V.atPair G.Bdy p e)
        (zu : V.mem z U) (name : z = B ∨ V.mem z i ∨ ∃ k, V.mem k n ∧ V.app t k = z) :
        sharpEMInst V U S e h z := by
      have source : ∃ x, V.mem x U ∧ sharpEMFrameVaries V B i n s t x z := by
        rcases name with eq|zi|⟨k,kn,kz⟩
        · exact ⟨z,zu,.inl ⟨rfl,.inl eq⟩⟩
        · exact ⟨z,zu,.inl ⟨rfl,.inr zi⟩⟩
        · exact ⟨_,(ls.1.2 _ kn).1,.inr ⟨k,kn,rfl,kz⟩⟩
      obtain ⟨x,xu,xz⟩ := source
      obtain ⟨u,um,gu,sat⟩ := all e x ec pe xu
      obtain ⟨v,vm,hv⟩ := sharp_assignment_push_exists zu hm
      have uv := sharp_actual_em_tuple_push gm hm gh xz um vm gu hv
      have row := before _ _ _ ec (G.decrease _ _ pc ec (.inr (.inr pe))) um vm uv
      exact ⟨v,vm,hv,row.mp sat⟩
    apply Classical.byContradiction
    intro none
    apply notClause
    refine .inr (.inr ⟨tag,?_⟩)
    intro d y dc pd yu
    apply Classical.byContradiction
    intro failed
    obtain ⟨y,least⟩ := sharp_actual_em_least_failure G cut dc hm ⟨y,yu,failed⟩
    have yu := least.1
    have bad := least.2.1
    have absent := fun name => bad (named _ _ dc pd yu name)
    have outside : y ≠ B ∧ ¬ V.mem y i ∧ ∀ k, V.mem k n → V.app t k ≠ y :=
      ⟨fun eq => absent (.inl eq),fun yi => absent (.inr (.inl yi)),
        fun k kn ky => absent (.inr (.inr ⟨k,kn,ky⟩))⟩
    have fresh (r : V.obj) (rw' : V.mem r V.omega) : V.app h r ≠ y := by
      intro ry
      rcases gh r rw' with ⟨eq,fx⟩|⟨k,kn,_,kt⟩
      · have yx := (eq.trans ry).symm
        exact fx.elim (fun xb => outside.1 (yx.trans xb)) (fun xi => outside.2.1 (yx.symm ▸ xi))
      · exact outside.2.2 _ kn (kt.trans ry)
    obtain ⟨v,vm,hv⟩ := sharp_assignment_push_exists yu hm
    exact none ⟨d,y,⟨pc,dc,pd,(reader.env _).mpr gm,(reader.env _).mpr hm,gh,yes,no,before,
      all,named,yu,outside,fresh,bad,v,(reader.env _).mpr vm,hv,fun sat => bad ⟨v,vm,hv,sat⟩⟩,least⟩

end IU13B2.Dyadic.InternalTree.Loom
