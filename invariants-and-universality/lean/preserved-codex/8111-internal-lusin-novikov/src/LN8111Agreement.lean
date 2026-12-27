import LN8111Readback

/-! Read the actual second coordinate on the triple chart.
The domain guard is indispensable even for the all-zero real. -/
open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8111DC.LN
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}
variable {r : Real M} {q w n : N M} {p : Plays M} {f : Fn M}

def playMap (M : Model.{u}) : Chart.Continuous (triple M) (plays M) where
  map := fun z => z.1
  raw := firstObj M
  defn := fstD
  correct := fun z => fst_pair ((plays M).addr z.1) z.2.v
  mod := fun _ n => ⟨n,fun _ e => e.1⟩

theorem coded_equiv (B : Basis C) {P Q : C.X → Prop}
    (p : Coded B P) (s : Coded B Q) : Coded B (fun x => P x ↔ Q x) := by
  apply coded_congr B (coded_and B (coded_neg B (coded_and B p (coded_neg B s)))
    (coded_neg B (coded_and B s (coded_neg B p))))
  intro x
  exact ⟨fun d => ⟨fun e => e.2 (d.mp e.1),fun e => e.2 (d.mpr e.1)⟩,
    fun c => ⟨fun a => not_not.mp fun b => c.1 ⟨a,b⟩,
      fun a => not_not.mp fun b => c.2 ⟨a,b⟩⟩⟩

def secondOn (M : Model.{u}) (i : N M) (z : M.obj) :=
  bit (view M (secondObj M z)) i = 1

theorem second_on (i : N M) (t : Triple M) :
    secondOn M i ((triple M).addr t) ↔ bit t.2 i = 1 := by
  change bit (view M (secondObj M (M.ordered (addr t.1) t.2.v))) i = 1 ↔ _
  rw [snd_pair,view_eq]

theorem second_family (M : Model.{u}) : FamilyD (secondOn M) :=
  fun n v => (bitD (RV.view (sndD v)) n).eq (Num.const 1)

theorem second_coded (dc : DC M) (i : N M) :
    Coded (tripleBasis M) (fun t => secondOn M i ((triple M).addr t)) := by
  obtain ⟨E,_,e⟩ := (triple M).select_event (P:=secondOn M i)
    (second_family M (Num.const _) (V.root M))
  apply coded_congr (tripleBasis M) _ (fun t => (e t).symm)
  apply coded_open _ dc
  intro t h
  refine ⟨S i,fun s g => (e s).mpr ((second_on i s).mpr ?_)⟩
  exact (g.2 i (next i)).symm.trans ((second_on i t).mp ((e t).mp h))

def predicted (r : Real M) (q w i : N M) (z : M.obj) :=
  Isolated r (firstObj M z) q w ∧ bit (output r (firstObj M z) q w) i = 1

theorem predicted_at (r : Real M) (q w i : N M) (t : Triple M) :
    predicted r q w i ((triple M).addr t) ↔
      Isolated r (addr t.1) q w ∧ bit (output r (addr t.1) q w) i = 1 := by
  change predicted r q w i (M.ordered (addr t.1) t.2.v) ↔ _
  rw [predicted,fst_pair]

theorem predicted_family (r : Real M) (q w : N M) : FamilyD (predicted r q w) := by
  intro Γ A i z n v
  have d := isolatedBranchD (RV.const r) (fstD v) (Num.const q) (Num.const w)
  exact (isolatedD (RV.const r) (fstD v) (Num.const q) (Num.const w)).and
    ((bitD (realD d) n).eq (Num.const 1))

theorem predicted_coded (dc : DC M) (h : Thin r) (q w i : N M) :
    Coded (tripleBasis M) (fun t => predicted r q w i ((triple M).addr t)) :=
  coded_congr _ (extract _ dc ((playMap M).preimage (output_bit h q w i 1)))
    (predicted_at r q w i)

def mismatch (r : Real M) (q w i : N M) (z : M.obj) :=
  ¬ (secondOn M i z ↔ predicted r q w i z)
theorem mismatch_family (r : Real M) (q w : N M) : FamilyD (mismatch r q w) :=
  fun n v => ((second_family M n v).iff (predicted_family r q w n v)).neg

theorem matching (r : Real M) (q w : N M) (t : Triple M)
    (d : Isolated r (addr t.1) q w) :
    t.2 = output r (addr t.1) q w ↔ ¬∃ i, mismatch r q w i ((triple M).addr t) := by
  have e (i : N M) : mismatch r q w i ((triple M).addr t) ↔
      ¬(M.mem i.v t.2.v ↔ M.mem i.v (output r (addr t.1) q w).v) := by
    rw [mismatch,second_on,predicted_at,and_iff_right d,bit_one,bit_one]
  constructor
  · rintro eq ⟨i,s⟩
    apply (e i).mp s
    rw [eq]
  intro a
  exact Real.by_mem fun i => not_not.mp fun b => a ⟨i,(e i).mpr b⟩

def Slot (r : Real M) (q w : N M) (t : Triple M) :=
  Isolated r (addr t.1) q w ∧ t.2 = output r (addr t.1) q w

theorem domain_borel (h : Thin r) (q w : N M) :
    (plays M).Borel (fun p => Isolated r (addr p) q w) :=
  from_visible (P:=fun z => Isolated r z q w) (fun σ => isolated_visible σ h q w)

theorem slot_coded (dc : DC M) (h : Thin r) (q w : N M) :
    Coded (tripleBasis M) (Slot r q w) := by
  have b := coded_union (tripleBasis M) dc (mismatch_family r q w)
    (fun i => coded_neg _ (coded_equiv _ (second_coded dc i) (predicted_coded dc h q w i)))
  have d := extract (tripleBasis M) dc ((playMap M).preimage (domain_borel h q w))
  apply coded_congr _ (coded_and _ d (coded_neg _ b))
  exact fun t => and_congr_right (fun e => matching r q w t e)

end IU8111DC.LN
