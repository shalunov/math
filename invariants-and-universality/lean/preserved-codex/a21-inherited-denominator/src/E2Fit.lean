import E2Schedules
import E2Trace

/-! Admission at a single phase: the numerical capacity is inhabited, and
every actual balanced entry of this width has the displayed counts.
The witness below asserts no symbolic conditions beyond balancedness. -/
noncomputable section
namespace ToralAbC.Nested.Budget
open Symbolic

namespace Packet
variable {ι : Type} [Fintype ι] (F : Packet ι)
variable (U : Phase Bits F.n) (e : Tolerances)

def Fit (W : Words Bits F.n U.a U.s) :=
  let m := Instruction.move U W.instruction e
  W.c.val = F.c ∧ m.k.val = F.k ∧ MoveLaw m F.b F.A ∧
  (∀ w, W.instruction.Implements e w (m.h w)) ∧
  (∀ w j x, Fintype.card {i // W.letters w (i,j) = x} = multiplicity F.n F.a F.b F.A)

theorem fit (ha : U.a = F.a) (hs : U.s.val = 2^F.b)
    (W : Words Bits F.n U.a U.s) (hc : W.c.val = F.c) : F.Fit U e W := by
  have cert : Certificate F.n F.b F.A U.s.val W.c.val := ⟨hs,F.row_budget,hc⟩
  obtain ⟨hm,hi,hw⟩ := word_law (u := U) W e cert
  refine ⟨hc,?_,hm,hi,?_⟩
  · exact hm.2.2.1.trans (congrArg (fun a => total F.n a F.A) ha)
  · exact fun w j x => (hw w j x).trans (congrArg (fun a => multiplicity F.n a F.b F.A) ha)

def lower := max (4*Scale.R (F.n+2)^2) (9*(Rows.prevEll U.past)^2)

theorem single_stage (ha : U.a = F.a) (hs : U.s.val = 2^F.b)
    (ratio : Pos) (he : Even (U.s.val*ratio.val)) :
    ∃ W : Words Bits F.n U.a U.s,
    W.ratio = ratio ∧ F.Fit U e W ∧ W.lower = F.lower U ∧ W.divisor.val = 1 ∧
    ∃ l : Pos, F.lower U ≤ l.val ∧ (Instruction.move U W.instruction e).PowerChoice e l := by
  have hm : U.s.val^2 ∣ F.c := by rw [hs];exact column_square F.certificate
  have hd : U.s.val ∣ Twist.blocks F.n U.a.q * F.c :=
    dvd_mul_of_dvd_right (Nat.dvd_of_pow_dvd (by decide : 1 ≤ 2) hm) _
  obtain ⟨f,hf⟩ := balanced_exists ratio.val hd
  let W : Words Bits F.n U.a U.s :=
    ⟨⟨F.c,columns_pos _ _⟩,hm,ratio,he,F.lower U,⟨1,by decide⟩,fun _ => f,fun _ => hf⟩
  let m := Instruction.move U W.instruction e
  obtain ⟨l,hl⟩ := m.select_pow2 e ⟨0,rfl⟩
  exact ⟨W,rfl,F.fit U e ha hs W rfl,rfl,rfl,l,hl.2.1,hl⟩

theorem book_fit (B : Book Bits)
    (ha : ((B.path e).phase e F.n).a = F.a)
    (hs : ((B.path e).phase e F.n).s.val = 2^F.b)
    (hc : (B.entry e F.n).c.val = F.c) :
    Stage B e F.n F.b F.A ∧ ((B.path e).step e F.n).k.val = F.k ∧
    countAt B e F.n = multiplicity F.n F.a F.b F.A := by
  have h := stage B e (n := F.n) (b := F.b) (A := F.A) ⟨hs,F.row_budget,hc⟩
  exact ⟨h,h.1.2.2.1.trans (congrArg (fun a => total F.n a F.A) ha),
    h.2.1.trans (congrArg (fun a => multiplicity F.n a F.b F.A) ha)⟩

end Packet

/-- An actual finite set of histories, with potentially different demands on
every observation. Equality of the stage width arises before choosing any row. -/
def histories (n b v w : ℕ) (hv : 3 ≤ v) (U : Phase Bits n)
    (d : Word Bits (n+1) → Demand) : Packet (Word Bits (n+1)) :=
  ⟨n,U.a,b,v,w,hv,d⟩

theorem history_count (n : ℕ) : Fintype.card (Word Bits (n+1)) = 2^(n+1) := by
  change Fintype.card (Fin (n+1) → Bool) = _
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

theorem history_fit {n b v w : ℕ} (hv : 3 ≤ v) (U : Phase Bits n)
    (hs : U.s.val = 2^b) (d : Word Bits (n+1) → Demand) (e : Tolerances) :
    let F := histories n b v w hv U d
    F.Law ∧
    (∀ W : Words Bits n U.a U.s, W.c.val = F.c → F.Fit U e W) ∧
    (∃ W : Words Bits n U.a U.s, F.Fit U e W ∧
      ∃ l : Pos, F.lower U ≤ l.val ∧ (Instruction.move U W.instruction e).PowerChoice e l) := by
  let F := histories n b v w hv U d
  obtain ⟨W,_,fit,_,_,l,hlo,hp⟩ := F.single_stage U e rfl hs ⟨2,by decide⟩
    ⟨U.s.val,by simp only [mul_two]⟩
  exact ⟨F.law,F.fit U e rfl hs,W,fit,l,hlo,hp⟩

end ToralAbC.Nested.Budget
