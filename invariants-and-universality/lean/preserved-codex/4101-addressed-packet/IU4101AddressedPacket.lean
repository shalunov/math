import IU4101CanonicalRawPoint
import IU4101PhysicalChildFiber

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101PhysicalPacketRoster IU4101PhysicalEdgeRows IU4101PhysicalChildFiber IU4101PhysicalConeAction
open IU4101OrdinalAlphabet IU4101OrdinalRecordRoster IU4101SuccessorRecords IU4101PhysicalCandidate
open IU4101FrozenAncestors IU4101PhysicalRecordRestriction IU4101LimitLocation IU4101RenderedRestrictionWords IU4101LimitMarkerDigits IU4101LimitActualPath IU4102.Native Classical
noncomputable section
namespace IU4101AddressedPacket
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 85000000
set_option maxRecDepth 15000

theorem along_eq_on_reads (P : RawPlan M) (L B C E D p q : M.obj) (u n : N M)
    (same : ∀ i : N M, i < n → read M p i.v = read M q i.v) :
    along P L B C E D p u n = along P L B C E D q u n := by
  let Q (n : N M) := (∀ i : N M, i < n → read M p i.v = read M q i.v) →
    along P L B C E D p u n = along P L B C E D q u n
  have code : IU823FO.D (base M) (fun x => Q (asN M x)) := by
    let n := Num.norm (V.root M)
    apply IU823FO.D.imp
    · apply IU823FO.D.allN
      let i := Num.norm (V.last (base M))
      exact (i.lt n.up).imp (((V.const p).rd i.v).eq ((V.const q).rd i.v))
    · exact (along_code P L B C E (V.const D) (V.const p) (Num.const u) n).eq
        (along_code P L B C E (V.const D) (V.const q) (Num.const u) n)
  apply IU823FO.D.ind (r:=Q) code _ _ n same
  · intro _
    unfold along
    rw [iter_zero _ (fun a b => along_step_code P L B C E (V.const D) (V.const p) (Num.const u) a b),
      iter_zero _ (fun a b => along_step_code P L B C E (V.const D) (V.const q) (Num.const u) a b)]
  · intro i ih h
    have hq := ih (fun _ z => h _ (IU823FO.trans z (next i)))
    rw [along_succ,along_succ]
    unfold alongStep
    rw [hq,h i (next i)]

theorem old_prefix_reads {p : M.obj} {n : N M}
    (gp : IU4103.maps p n.v M.omega) (a : N M) :
    ∀ i : N M, i < n → read M (childWord p n a) i.v = read M p i.v := by
  obtain ⟨maps,past,_⟩ := old_word_prefix gp a
  intro i hi
  have v := legal_read_old gp (show M.mem i.v n.v from hi)
  have h := (past (M.ordered i.v (read M p i.v))).mp ((val_iff _ _ _).mp v)
  exact read_old maps ((val_iff _ _ _).mpr h.1)

theorem child_packet_exact {P : RawPlan M} {L W B C E D u i p : M.obj}
    (trees : AddressTrees M.omega P.a L W) (ua : M.mem u P.a)
    {n : N M} (ir : IU4102.rel L u n.v i) (gp : IU4103.maps p n.v M.omega) (j : N M) :
    let k := slotNumber W i p n j
    let par := if n = 0 then noParent M else parentFrom P (along P L B C E D p (rankIndex P u) n)
    IU4102.val (wordBank W i) (childWord p n j) k.v ∧
    allPacket P L W B C E D i k = packetAt P B C E D (rankIndex P i) j par := by
  let k := slotNumber W i p n j
  let ch := childWord p n j
  obtain ⟨f,fi,g,_,inj⟩ := trees.words.slots u n.v i (S n).v ua ir (original_succ n)
  have bank := word_bank_read trees.words fi
  have defined := legal_read_old g (old_word_prefix gp j).1
  have eq : k.v = read M f ch := by
    unfold k slotNumber
    rw [bank]
    let obj : N M := ⟨read M f ch,(IU4103.typed g defined).2⟩
    exact congrArg N.v (asN_v obj)
  have hc : IU4102.val (wordBank W i) ch k.v := by
    rw [bank,eq]
    exact defined
  have wc : slotWord W i k = ch := by
    have cmp := (slot_word_read trees ua ir k).2
    rw [bank] at cmp hc
    exact inj _ _ _ cmp hc
  refine ⟨hc,?_⟩
  rw [all_packet_addressed trees ua ir, wc, along_succ]
  unfold alongStep
  rw [exact_rung_index trees ua ir,(old_word_prefix gp j).2.2,asN_v j,
    along_eq_on_reads P L B C E D ch p (rankIndex P u) n (old_prefix_reads gp j)]

/-- An actual arbitrary-height successor occurrence below the
prescribed physical parent word: any valid new local record is
realized in that very child's roster, with the complete inherited
parent payload and matching last digit. -/
theorem actual_record_child {P : RawPlan M} {L W B C E D u i p x : M.obj}
    (trees : AddressTrees M.omega P.a L W) (ua : M.mem u P.a)
    {n : N M} (ir : IU4102.rel L u n.v i) (gp : IU4103.maps p n.v M.omega)
    (hx : LogicalRecord P B C E D (beforeRank P (rankIndex P i)) (rankIndex P i) x) :
    ∃ j k : N M, k = slotNumber W i p n j ∧
      IU4102.val (wordBank W i) (childWord p n j) k.v ∧
      realize P B C E D (allPacket P L W B C E D i k) = x ∧
      parentPart (allPacket P L W B C E D i k) =
        (if n = 0 then noParent M else parentFrom P (along P L B C E D p (rankIndex P u) n)) := by
  obtain ⟨j,hj⟩ := ranked_record_onto hx
  obtain ⟨rw,eq⟩ := child_packet_exact (B:=B) (C:=C) (E:=E) (D:=D) trees ua ir gp j
  obtain ⟨_,_,par,record,_⟩ := packet_at_fields P B C E D (rankIndex P i) j _
  exact ⟨j,_,rfl,rw,by rw [eq,record,hj],by rw [eq,par]⟩

end IU4101AddressedPacket
