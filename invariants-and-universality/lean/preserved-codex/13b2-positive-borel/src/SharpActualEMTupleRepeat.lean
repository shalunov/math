import SharpActualEMTupleUniform
import SharpActualEMTupleMount
import SharpActualEMLargeFiber
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B i n U C S F D δ r t T s : V.obj} {J : V.obj → Prop}

/-- One pair of n-tuples, every internal assignment pair and every code. -/
def sharpEMTupleAgreement (V : ZFCModel.{0}) (B i n U C S s t : V.obj) : Prop :=
  ∀ a b, V.Map a V.omega U → V.Map b V.omega U →
    (∀ h, V.mem h V.omega → sharpEMFrameVaries V B i n s t (V.app a h) (V.app b h)) →
    ∀ c, V.mem c C → (V.atPair S c a ↔ V.atPair S c b)

/-- Equality of the two literal word sections really does compare all
corresponding assignments, including those using nonstandard indices. -/
theorem sharp_actual_em_tuple_sections (fm : V.Map F δ D)
    (ls : sharpEMFrameLater V U J i n (V.app F r))
    (lt : sharpEMFrameLater V U J i n (V.app F t))
    (a : sharpEMTupleSection V n F i B C S r T)
    (b : sharpEMTupleSection V n F i B C S t T) :
    sharpEMTupleAgreement V B i n U C S (V.app F r) (V.app F t) := by
  obtain ⟨x,A,K,W,Z,α,Y,rx,⟨_,m⟩,_,h⟩ := a
  obtain ⟨y,A',K',W',Z',α',Y',ty,⟨_,m'⟩,_,h'⟩ := b
  have aa := V.laws.ext A A' (fun z => (m.names z).trans (m'.names z).symm)
  subst A'
  have kk := V.laws.ext K K' (fun z => (m.key z).trans (m'.key z).symm)
  subst K'
  have ww := V.laws.ext W W' (fun z => (m.words z).trans (m'.words z).symm)
  subst W'
  rw [← map_at fm rx] at m
  rw [← map_at fm ty] at m'
  intro a b am bm ab c cc
  obtain ⟨w,hw,wa,wb⟩ := sharp_actual_em_tuple_word ls lt m m' am bm ab
  rw [← wa,← wb]
  exact (h.2 _ _ cc hw).symm.trans (h'.2 _ _ cc hw)

/-- The ordinal is chosen before the cap and the truth set. The result
applies to an arbitrary table S on C and internal assignments into U. -/
theorem sharp_actual_em_tuple_repeat (V : ZFCModel.{0}) (B i n C L : V.obj) :
    ∃ δ, V.Ordinal δ ∧ ∀ U S F D, V.isTrans U → V.mem B U → V.mem i U →
      V.Map F δ D → (∀ r, V.mem r δ → V.Map (V.app F r) n U) →
      ∃ T A, (¬ V.AtMost A L) ∧
        ∀ r, V.mem r A → V.mem r δ ∧ sharpEMTupleSection V n F i B C S r T := by
  obtain ⟨A,K,names,key⟩ := sharp_actual_em_alphabet V n (V.succ i) B
  obtain ⟨W,words⟩ := V.map_space V.omega K
  obtain ⟨X,cart⟩ := V.cartesian C W
  obtain ⟨δ,oδ,large⟩ := sharp_actual_em_large_fiber V (V.power X) L
  refine ⟨δ,oδ,fun U S F D tr bu iu fm maps => ?_⟩
  obtain ⟨φ,sat⟩ := sharp_actual_em_uniform_tuple_section 5 6 7 8 9 10 0 1
  obtain ⟨R,rel⟩ := V.relate δ (V.power X) (push n (push F (push i (push B (push C (V.env S))))))
    (fun s => sharpEMTupleSection V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1)) ⟨φ,sat V⟩
  change V.Rel δ (V.power X) R (sharpEMTupleSection V n F i B C S) at rel
  have covers (r : V.obj) (rd : V.mem r δ) :
      ∃ T, V.mem T (V.power X) ∧ sharpEMTupleSection V n F i B C S r T := by
    obtain ⟨A',K',W',Z,α,Y,_,_,_,_,gm,m⟩ := sharp_actual_em_mount_at_seed tr iu bu (maps _ rd)
    have aa := V.laws.ext A A' (fun z => (names z).trans (m.names z).symm)
    subst A'
    have kk := V.laws.ext K K' (fun z => (key z).trans (m.key z).symm)
    subst K'
    obtain ⟨T,h⟩ := sharp_actual_em_word_section m.mounted C S
    refine ⟨T,(V.laws.power_spec _ _).mpr ?_,_,_,_,_,_,_,_,(fm.2 _ rd).2,⟨gm,m⟩,m.mounted,h⟩
    intro z zt
    obtain ⟨c,w,cc,ww,rfl⟩ := h.1 _ zt
    exact (cart _).mpr ⟨c,w,cc,(words _).mpr ((m.words _).mp ww),rfl⟩
  obtain ⟨T,H,tx,fiber,size⟩ := large R (fun r rd => by
    obtain ⟨T,tx,h⟩ := covers r rd
    exact ⟨T,tx,(rel.2 r T rd tx).mpr h⟩)
  refine ⟨T,H,size,fun r rh => ?_⟩
  obtain ⟨rd,pair⟩ := (fiber _).mp rh
  exact ⟨rd,(rel.2 r T rd tx).mp pair⟩
end IU13B2.Dyadic.InternalTree.Loom
