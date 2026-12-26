import OrdinaryGuests1634

/-! §16.3.4 at the level of Boolean forcing models. The same initial
graph is used for the two different continuations. The plain extension
omits that graph. Two-valued consequences are separate theorems. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Finish
open Cardinal Order EastonGround EastonBV IU1631 Borel FaceRead
open IU.Model1636 IU.Model1636.Steps IU.Root.Ch17.JointGroups

def FourOutcome : Prop :=
  M3Result ∧ ∃ D : Name World, HostAt ⊤ (omitOne World) D

def PlainOutcome : Prop :=
  PlainResult ∧ ∀ (D : Name Last.{0}) (p : Last.{0}), HostAt p (axisOne Last) D → p = ⊥

def CohenOutcome (g : IU1635.Gates theta nu) (L : IntervalLadderSystem lam nu) : Prop :=
  GraphResult g L ∧
  (∃ D : Name (Ending g.Full), HostAt ⊤ (axisOne (Ending g.Full)) D) ∧
  ∀ (D : Name (Ending g.Full)) (p : Ending g.Full),
    HostAt p (axisOne (Ending g.Full)) D → ∀ k,
      p ⊓ bitTest (fun x y => asDecoder D x y k) = ⊥ ∧
      p ⊓ oneBit (fun x y => asDecoder D x y k) = ⊥

def PositiveOutcome {g : IU1635.Gates theta nu} (L : IntervalLadderSystem lam nu)
    (F : Table g.Full) (e : Roster) (W : Name (PosetRO (Pair F e))) : Prop :=
  Wins F ∧ Function.Surjective e ∧ IU1635.Preserves (Pair F e) ∧
  IU1635.CC (Pair F e) lam ∧ #(Pair F e) ≤ theta ∧
  ModelData (PosetRO (Pair F e)) L W ∧
  FinalComparison (g := g) (inclusion F e) W ∧
  HostAt ⊤ (axisOne _) (encode (both (realizedDecoder W))) ∧
  graphBits 2 (encode (both (realizedDecoder W))) ∧
  HostAt ⊤ (omitOne _) (encode (alternate (realizedDecoder W))) ∧
  graphBits 4 (encode (alternate (realizedDecoder W)))

theorem four_outcome (h : M3Result) : FourOutcome := by
  obtain ⟨_,D,_,hd⟩ := h.2.2.2.2
  exact ⟨h,encode D,face_host hd⟩

theorem plain_outcome (h : PlainResult) : PlainOutcome := by
  refine ⟨h,?_⟩
  obtain ⟨_,_,_,_,_,_,_,hn,_⟩ := h
  exact fun D _ hd => bot_unique ((square_reflect hd).trans
    ((le_iSup realUniversal (asDecoder D)).trans_eq hn))

theorem cohen_outcome {g : IU1635.Gates theta nu} {L : IntervalLadderSystem lam nu}
    (h : GraphResult g L) : CohenOutcome g L := by
  refine ⟨h,?_⟩
  obtain ⟨_,_,_,_,⟨F,_,hf,_⟩,_,_,hn⟩ := h
  refine ⟨⟨encode (both F),square_host hf⟩,fun D _ hd k => ?_⟩
  have hh := square_reflect hd
  exact ⟨bot_unique ((inf_le_inf_right _ hh).trans_eq (hn (asDecoder D) k).1),
    bot_unique ((inf_le_inf_right _ hh).trans_eq (hn (asDecoder D) k).2)⟩

/-- The complete comparison, with no realization, projection,
chain-condition, graph or test supplied by the caller. -/
theorem lmsw56_forcing (h : GCH₀) :
    FourOutcome ∧ PlainOutcome ∧
    ∃ (g : IU1635.Gates theta nu) (L : IntervalLadderSystem lam nu),
      Nonempty g.Full ∧ g.Signed ∧ g.Size ∧ g.Closed ∧ g.CC ∧
      IU1635.Universal g.Full (succ nu) g.host ∧ CohenOutcome g L ∧
      ∃ (F : Table g.Full) (e : Roster) (W : Name (PosetRO (Pair F e))),
        PositiveOutcome (g := g) L F e W := by
  obtain ⟨_,_,g,L,hn,hsg,hs,hc,hcc,hu,hg,_⟩ := ready_at_graph h
  obtain ⟨F,e,W,hF,he,hp,hchain,hsz,hw,hm,hr,hg',hfinal⟩ :=
    at_graph h hs hc hcc hu hg.1
  have pos := hfinal.2.2.2.2.1
  obtain ⟨_,ht,hd,_,_,_,_,ht4,hd4⟩ := pos
  exact ⟨four_outcome hm,plain_outcome hr,g,L,hn,hsg,hs,hc,hcc,hu,cohen_outcome hg',
    F,e,W,hF,he,hp,hchain,hsz,hw,hfinal,square_host hd,square_bits hd ht,
    face_host hd4,bit_graph hd4.1 ht4⟩

end IU1634.Finish
