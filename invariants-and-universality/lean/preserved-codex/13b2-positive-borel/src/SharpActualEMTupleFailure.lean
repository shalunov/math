import SharpActualEMTupleBad
import SharpActualEMTuplePush
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V} {J : V.obj → Prop}
  {B U γ i n s t C E S a b c p g h : V.obj}

/-- A least-rank disagreement oriented from the true universal to the
false one. Every body holds on the target at every available name.
The failing assignment is recorded in the original assignment stock. -/
structure SharpEMTupleFailure (G : SharpEMDecoder V)
    (B U i n s t E S p d g h y : V.obj) : Prop where
  root : V.mem p G.C
  body : V.mem d G.C
  edge : V.atPair G.Bdy p d
  ge : V.mem g E
  he : V.mem h E
  varies : ∀ r, V.mem r V.omega → sharpEMFrameVaries V B i n s t (V.app g r) (V.app h r)
  yes : V.atPair S p g
  no : ¬ V.atPair S p h
  before : ∀ q u v, V.mem q G.C → V.mem (V.app G.K q) (V.app G.K p) →
    V.Map u V.omega U → V.Map v V.omega U →
    (∀ r, V.mem r V.omega → sharpEMFrameVaries V B i n s t (V.app u r) (V.app v r)) →
    (V.atPair S q u ↔ V.atPair S q v)
  universal : ∀ e x, V.mem e G.C → V.atPair G.Bdy p e → V.mem x U → sharpEMInst V U S e g x
  named : ∀ e z, V.mem e G.C → V.atPair G.Bdy p e → V.mem z U →
    (z = B ∨ V.mem z i ∨ ∃ k, V.mem k n ∧ V.app t k = z) → sharpEMInst V U S e h z
  target : V.mem y U
  outside : y ≠ B ∧ ¬ V.mem y i ∧ ∀ k, V.mem k n → V.app t k ≠ y
  fresh : ∀ r, V.mem r V.omega → V.app h r ≠ y
  failed : ¬ sharpEMInst V U S d h y
  witness : ∃ v, V.mem v E ∧ sharpAssignmentPush V h v y ∧ ¬ V.atPair S d v

private theorem emTupleOneSide {X I R L : V.obj}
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
    ∃ d y, SharpEMTupleFailure G B U i n s t E S p d g h y := by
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
    intro bad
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
    exact none ⟨d,y,pc,dc,pd,(reader.env _).mpr gm,(reader.env _).mpr hm,gh,yes,no,before,
      all,named,yu,outside,fresh,bad,v,(reader.env _).mpr vm,hv,fun sat => bad ⟨v,vm,hv,sat⟩⟩

/-- A disagreement at any internal code forces a missing instance on
one side. Foundation is applied only to the internal set of bad ranks
for these two tuples. Reversing the direction reverses both tuples. -/
theorem sharp_actual_em_tuple_failure (G : SharpEMDecoder V)
    (frame : sharpEMTicketFrame V B U C E S)
    (og : V.Ordinal γ) (bg : V.sub B γ)
    (ord : ∀ j, J j → V.Ordinal j ∧ V.mem γ j)
    (ji : J i) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V U J i n s) (lt : sharpEMFrameLater V U J i n t)
    (am : V.Map a V.omega U) (bm : V.Map b V.omega U)
    (ab : ∀ r, V.mem r V.omega → sharpEMFrameVaries V B i n s t (V.app a r) (V.app b r))
    (cc : V.mem c C) (diff : ¬ (V.atPair S c a ↔ V.atPair S c b)) :
    ∃ p d g h y, SharpEMTupleFailure G B U i n s t E S p d g h y ∨
      SharpEMTupleFailure G B U i n t s E S p d h g y := by
  obtain ⟨hc,_,_,_,_,reader⟩ := sharp_actual_em_slice_reader G frame
  rw [hc] at cc
  obtain ⟨Bad,bad⟩ := sharp_actual_em_bad_tuple G ls.1 lt.1 B i S
  have k := G.rank.2 _ cc
  have b₀ := (bad _).mpr ⟨k.1,c,a,b,cc,k.2,am,bm,ab,diff⟩
  obtain ⟨r,rb,least⟩ := V.laws.foundation Bad (nonempty_set b₀)
  obtain ⟨_,p,g,h,pc,pr,gm,hm,gh,fail⟩ := (bad r).mp rb
  rw [← map_at G.rank pr] at least
  have before (q u v : V.obj) (qc : V.mem q G.C)
      (qp : V.mem (V.app G.K q) (V.app G.K p))
      (um : V.Map u V.omega U) (vm : V.Map v V.omega U)
      (uv : ∀ r, V.mem r V.omega → sharpEMFrameVaries V B i n s t (V.app u r) (V.app v r)) :
      V.atPair S q u ↔ V.atPair S q v := by
    apply Classical.byContradiction
    intro ne
    have qk := G.rank.2 _ qc
    exact least _ qp ((bad _).mpr ⟨qk.1,q,u,v,qc,qk.2,um,vm,uv,ne⟩)
  by_cases yes : V.atPair S p g
  · have no : ¬ V.atPair S p h := fun h' => fail ⟨fun _ => h',fun _ => yes⟩
    obtain ⟨d,y,f⟩ := emTupleOneSide reader og bg ord ji nw ls lt pc gm hm gh before yes no
    exact ⟨p,d,g,h,y,.inl f⟩
  · have yh : V.atPair S p h := Classical.byContradiction fun nh =>
      fail ⟨fun q => (yes q).elim,fun q => (nh q).elim⟩
    obtain ⟨d,y,f⟩ := emTupleOneSide reader og bg ord ji nw lt ls pc hm gm
      (sharp_actual_em_tuple_symm gh)
      (fun q u v qc qp um vm uv => (before q v u qc qp vm um (sharp_actual_em_tuple_symm uv)).symm)
      yh yes
    exact ⟨p,d,g,h,y,.inr f⟩

end IU13B2.Dyadic.InternalTree.Loom
