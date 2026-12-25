import IUGregoryActualRawDoubleNamedSlotGraph
import IUGregoryActualPairPacketProjection

open Set Function
open scoped Classical
namespace InvariantsUniversality.GregoryFragment

/-- A bounded work packet contains a literal graph row and a second
pair containing the keyed arithmetic certificate row and its
singleton. The singleton makes the existing bounded row verifier
reusable before any whole-omega graph exists. -/
def RawDoubleNamedSlotOmegaPacket (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ)
    (left : Bool) (base i packet : ℕ) : Prop :=
  ∃ graphRow tail, ModelsSetPair (rawMem E) packet graphRow tail ∧
    ∃ certRow one, ModelsSetPair (rawMem E) tail certRow one ∧
      (∀ r,rawMem E r one ↔ r=certRow) ∧
      (∃ cert,ModelsSetPair (rawMem E) certRow (nums i) cert) ∧
      ∃ j,ModelsSetPair (rawMem E) graphRow (nums i) (nums j) ∧
        RawDoubleNamedSlotEvidence E nums left base one i j

namespace DeltaFormula

def rawDoubleShiftSameKeyF {n : ℕ} (x pairRow : Fin n) : DeltaFormula n :=
  bindActualPair pairRow (fun u old _ => DeltaFormula.equal old (u x))

theorem realize_rawDoubleShiftSameKeyF {D : Type*} (R : D→D→Prop)
    {n : ℕ} (x pairRow : Fin n) (v : Fin n→D) :
    (rawDoubleShiftSameKeyF x pairRow).realize R v ↔ ∃ y,ModelsSetPair R (v pairRow) (v x) y := by
  unfold rawDoubleShiftSameKeyF
  have read := realize_bindActualPair_of_exactRead R pairRow
    (fun u old _ => DeltaFormula.equal old (u x)) v (fun old _=>old=v x)
    (fun a old b y=>by simp only [DeltaFormula.realize,Fin.snoc_castSucc,Fin.snoc_last])
  rw [read]
  constructor
  · rintro ⟨p,y,h,hp⟩
    subst p
    exact ⟨y,h⟩
  · rintro ⟨y,h⟩
    exact ⟨v x,y,h,rfl⟩

def rawDoubleShiftOmegaRowF {n : ℕ} (left : Bool) (om base x row one : Fin n) : DeltaFormula n :=
  bindActualPair row (fun u old new =>
    ((DeltaFormula.equal old (u x)).and (DeltaFormula.mem new (u om))).and
      (rawDoubleNamedSlotStepF left (u om) (u base) (u x) new (u one)))

theorem realize_rawDoubleShiftOmegaRowF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (ext : ∀ a b,(∀ i,rawMem E i a ↔ rawMem E i b)→a=b)
    {n : ℕ} (left : Bool) (om base x row one : Fin n) (v : Fin n→ℕ) {n₀ ix : ℕ}
    (hOm : v om=omega) (hBase : v base=nums n₀) (hX : v x=nums ix) :
    (rawDoubleShiftOmegaRowF left om base x row one).realize (rawMem E) v ↔
      ∃ j, ModelsSetPair (rawMem E) (v row) (nums ix) (nums j) ∧
        RawDoubleNamedSlotEvidence E nums left n₀ (v one) ix j := by
  let R := rawMem E
  let read (u : Fin n→Fin (n+4)) (old new : Fin (n+4)) :=
    ((DeltaFormula.equal old (u x)).and (DeltaFormula.mem new (u om))).and
      (rawDoubleNamedSlotStepF left (u om) (u base) (u x) new (u one))
  let Q (old new : ℕ) : Prop := old=nums ix ∧
    ∃ j, new=nums j ∧ RawDoubleNamedSlotEvidence E nums left n₀ (v one) ix j
  have exactRead := realize_bindActualPair_of_exactRead R row read v Q (fun a old b new => by
    let t : Fin (n+4)→ℕ := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) old) b) new
    have ho : t om.castSucc.castSucc.castSucc.castSucc=omega := by
      simpa only [t,Fin.snoc_castSucc] using hOm
    have hb : t base.castSucc.castSucc.castSucc.castSucc=nums n₀ := by
      simpa only [t,Fin.snoc_castSucc] using hBase
    have hx : t x.castSucc.castSucc.castSucc.castSucc=nums ix := by
      simpa only [t,Fin.snoc_castSucc] using hX
    let step := (rawDoubleNamedSlotStepF left om.castSucc.castSucc.castSucc.castSucc
      base.castSucc.castSucc.castSucc.castSucc x.castSucc.castSucc.castSucc.castSucc
      (Fin.last (n+3)) one.castSucc.castSucc.castSucc.castSucc).realize R t
    have known {j : ℕ} (hy : new=nums j) :
        step ↔ RawDoubleNamedSlotEvidence E nums left n₀ (v one) ix j := by
      have hy' : t (Fin.last (n+3))=nums j := by simpa only [t,Fin.snoc_last] using hy
      simpa only [step,t,RawDoubleNamedSlotEvidence,Fin.snoc_castSucc] using
        realize_rawDoubleNamedSlotStepF H ext left _ _ _ _ one.castSucc.castSucc.castSucc.castSucc t ho hb hx hy'
    simp only [read,DeltaFormula.realize,Fin.snoc_castSucc,Fin.snoc_last]
    change ((old=v x ∧ R new (v om)) ∧ step) ↔ Q old new
    rw [hX,hOm]
    constructor
    · rintro ⟨⟨he,hr⟩,hs⟩
      obtain ⟨j,hj⟩ := (H.2.2 new).mp hr
      exact ⟨he,j,hj,(known hj).mp hs⟩
    · rintro ⟨he,j,hj,hs⟩
      exact ⟨⟨he,(H.2.2 new).mpr ⟨j,hj⟩⟩,(known hj).mpr hs⟩)
  change (bindActualPair row read).realize R v ↔ _
  rw [exactRead]
  constructor
  · rintro ⟨old,new,hPair,rfl,j,rfl,p⟩
    exact ⟨j,hPair,p⟩
  · rintro ⟨j,hPair,p⟩
    exact ⟨nums ix,nums j,hPair,rfl,j,rfl,p⟩

def rawDoubleShiftOmegaPacketF {n : ℕ} (left : Bool) (om base x packet : Fin n) : DeltaFormula n :=
  bindActualPair packet (fun u graphRow tail =>
    bindActualPair tail (fun v certRow one =>
      (singletonSet one certRow).and
        ((rawDoubleShiftSameKeyF (v (u x)) certRow).and
          (rawDoubleShiftOmegaRowF left (v (u om)) (v (u base)) (v (u x)) (v graphRow) one))))

theorem realize_rawDoubleShiftOmegaPacketF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (ext : ∀ a b,(∀ i,rawMem E i a ↔ rawMem E i b)→a=b)
    {n : ℕ} (left : Bool) (om base x packet : Fin n) (v : Fin n→ℕ) {n₀ ix : ℕ}
    (hOm : v om=omega) (hBase : v base=nums n₀) (hX : v x=nums ix) :
    (rawDoubleShiftOmegaPacketF left om base x packet).realize (rawMem E) v ↔
      RawDoubleNamedSlotOmegaPacket E nums left n₀ ix (v packet) := by
  let R := rawMem E
  let read (u : Fin n→Fin (n+4)) (graphRow tail : Fin (n+4)) :=
    bindActualPair tail (fun w certRow one =>
      (singletonSet one certRow).and ((rawDoubleShiftSameKeyF (w (u x)) certRow).and
        (rawDoubleShiftOmegaRowF left (w (u om)) (w (u base)) (w (u x)) (w graphRow) one)))
  let spec (graphRow tail : ℕ) : Prop :=
    ∃ certRow one, ModelsSetPair R tail certRow one ∧
      (∀ r,R r one ↔ r=certRow) ∧
      (∃ cert,ModelsSetPair R certRow (nums ix) cert) ∧
      ∃ j,ModelsSetPair R graphRow (nums ix) (nums j) ∧
        RawDoubleNamedSlotEvidence E nums left n₀ one ix j
  change (bindActualPair packet read).realize R v ↔ RawDoubleNamedSlotOmegaPacket E nums left n₀ ix (v packet)
  unfold RawDoubleNamedSlotOmegaPacket
  refine realize_bindActualPair_of_exactRead R packet read v spec ?_
  intro a graphRow b tail
  let t : Fin (n+4)→ℕ := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) graphRow) b) tail
  change (bindActualPair (Fin.last (n+3))
    (fun w certRow one =>
      (singletonSet one certRow).and ((rawDoubleShiftSameKeyF (w x.castSucc.castSucc.castSucc.castSucc) certRow).and
        (rawDoubleShiftOmegaRowF left (w om.castSucc.castSucc.castSucc.castSucc)
          (w base.castSucc.castSucc.castSucc.castSucc) (w x.castSucc.castSucc.castSucc.castSucc)
          (w (Fin.last (n+1)).castSucc.castSucc) one)))).realize R t ↔ spec graphRow tail
  have inner := realize_bindActualPair_of_exactRead R (Fin.last (n+3))
    (fun w certRow one =>
      (singletonSet one certRow).and ((rawDoubleShiftSameKeyF (w x.castSucc.castSucc.castSucc.castSucc) certRow).and
        (rawDoubleShiftOmegaRowF left (w om.castSucc.castSucc.castSucc.castSucc)
          (w base.castSucc.castSucc.castSucc.castSucc) (w x.castSucc.castSucc.castSucc.castSucc)
          (w (Fin.last (n+1)).castSucc.castSucc) one))) t
    (fun certRow one =>
      (∀ r,R r one ↔ r=certRow) ∧
      (∃ cert,ModelsSetPair R certRow (nums ix) cert) ∧
      ∃ j,ModelsSetPair R graphRow (nums ix) (nums j) ∧
        RawDoubleNamedSlotEvidence E nums left n₀ one ix j)
    (fun c certRow d one => by
      let u : Fin (n+4+4)→ℕ := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc t c) certRow) d) one
      have ho : u om.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc=omega := by
        simpa only [u,t,Fin.snoc_castSucc] using hOm
      have hb : u base.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc=nums n₀ := by
        simpa only [u,t,Fin.snoc_castSucc] using hBase
      have hx : u x.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc=nums ix := by
        simpa only [u,t,Fin.snoc_castSucc] using hX
      have hRead := realize_rawDoubleShiftOmegaRowF H ext left
        om.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
        base.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
        x.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
        (Fin.last (n+1)).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (n+7)) u ho hb hx
      simp only [DeltaFormula.realize]
      change ((singletonSet (Fin.last (n+7)) (Fin.last (n+5)).castSucc.castSucc).realize R u ∧
        (rawDoubleShiftSameKeyF x.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
          (Fin.last (n+5)).castSucc.castSucc).realize R u ∧
        (rawDoubleShiftOmegaRowF left
          om.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
          base.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
          x.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
          (Fin.last (n+1)).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (n+7))).realize R u) ↔ _
      rw [hRead]
      simp only [realize_singletonSet,realize_rawDoubleShiftSameKeyF,u,t,
        Fin.snoc_last,Fin.snoc_castSucc,hX,R])
  simpa only [spec,t,Fin.snoc_last] using inner

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawDoubleShiftOmegaPacketF
