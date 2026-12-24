import IUPrintedTheorem458Stock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {b : Ordinal.{u}} {c : Ordinal.{v}} {S : Set (Rank b)} {lam : Rank b}

def TransferCofinal (S : Set (Rank b)) (lam : Rank b) : Prop :=
  ∀ r : Before lam,∃ s : S,r.1≤s.1 ∧ s.1<lam

variable (hS : TransferCofinal S lam)
include hS

theorem transferCeiling_exists (r : Before lam) :
    ∃ s : S,r.1≤s.1 ∧ s.1<lam ∧ ∀ t : S,r.1≤t.1→s≤t := by
  obtain ⟨t,ht,htLam⟩ := hS r
  let A : Set (Rank b) := {s | s∈S ∧ r.1≤s}
  obtain ⟨s,hs,hm⟩ := (placementRankWF b).has_min A ⟨t.1,t.2,ht⟩
  have mn (q : S) (hq : r.1≤q.1) : s≤q.1 := le_of_not_gt (hm q.1 ⟨q.2,hq⟩)
  exact ⟨⟨s,hs.1⟩,hs.2,(mn t ht).trans_lt htLam,mn⟩

def transferCeiling (r : Before lam) : S := (transferCeiling_exists hS r).choose

theorem transferCeiling_above (r : Before lam) : r.1≤(transferCeiling hS r).1 :=
  (transferCeiling_exists hS r).choose_spec.1

theorem transferCeiling_below (r : Before lam) : (transferCeiling hS r).1<lam :=
  (transferCeiling_exists hS r).choose_spec.2.1

theorem transferCeiling_le (r : Before lam) (s : S) (hs : r.1≤s.1) :
    transferCeiling hS r≤s :=
  (transferCeiling_exists hS r).choose_spec.2.2 s hs

theorem transferCeiling_kept (r : Before lam) (hr : r.1∈S) :
    transferCeiling hS r=⟨r.1,hr⟩ :=
  le_antisymm (transferCeiling_le hS r ⟨r.1,hr⟩ le_rfl) (transferCeiling_above hS r)

theorem transferCeiling_injective_origin (r : Before lam) (hr : r.1∉S) :
    r.1<(transferCeiling hS r).1 :=
  lt_of_le_of_ne (transferCeiling_above hS r)
    (fun h=>hr (h ▸ (transferCeiling hS r).2))

variable (e : S ≃o Rank c) (hLam : lam∈S)

def transferLocation (r : Before lam) : Before (e ⟨lam,hLam⟩) :=
  ⟨e (transferCeiling hS r),e.strictMono (transferCeiling_below hS r)⟩

theorem transferLocation_kept (r : Before lam) (hr : r.1∈S) :
    (transferLocation hS e hLam r).1=e ⟨r.1,hr⟩ := by
  simp only [transferLocation,transferCeiling_kept hS r hr]

theorem transferLocation_leaf (r : Before lam) (s : S) (hs : s.1<r.1) :
    e s<(transferLocation hS e hLam r).1 :=
  e.strictMono (hs.trans_le (transferCeiling_above hS r))

theorem transferLocation_of_no_kept_between {r s : Before lam}
    (h : r.1≤s.1) (hn : ∀ q : S,r.1≤q.1→s.1≤q.1) :
    transferLocation hS e hLam r=transferLocation hS e hLam s := by
  apply Subtype.ext
  apply congrArg e
  exact le_antisymm (transferCeiling_le hS r _ (h.trans (transferCeiling_above hS s)))
    (transferCeiling_le hS s _ (hn _ (transferCeiling_above hS r)))

theorem transferTarget_isSuccLimit (hLim : IsSuccLimit lam.1) :
    IsSuccLimit (e ⟨lam,hLam⟩).1 := by
  rw [Ordinal.isSuccLimit_iff,isSuccPrelimit_iff_succ_lt]
  have h0 : (0 : Ordinal.{u})<lam.1 := bot_lt_iff_ne_bot.mpr (Ordinal.isSuccLimit_iff.mp hLim).1
  let z : Before lam := ⟨⟨0,h0.trans lam.2⟩,h0⟩
  have q0 := (transferLocation hS e hLam z).2
  refine ⟨ne_of_gt (zero_le.trans_lt q0),fun a ha=>?_⟩
  let p : Rank c := ⟨a,ha.trans (e ⟨lam,hLam⟩).2⟩
  have hp : (e.symm p).1<lam := by
    have h : e.symm p < e.symm (e ⟨lam,hLam⟩) := e.symm.strictMono ha
    rw [e.symm_apply_apply] at h
    exact h
  have hsu := hLim.succ_lt hp
  let z' : Before lam := ⟨⟨succ (e.symm p).1.1,hsu.trans lam.2⟩,hsu⟩
  have hs : succ (e.symm p).1.1 ≤ (transferCeiling hS z').1.1 := transferCeiling_above hS z'
  have hsource : e.symm p < transferCeiling hS z' := (lt_succ (e.symm p).1.1).trans_le hs
  have htarget : p < (transferLocation hS e hLam z').1 := by
    rw [← e.apply_symm_apply p]
    exact e.strictMono hsource
  have htarget' : a < (transferLocation hS e hLam z').1.1 := htarget
  exact (succ_le_of_lt htarget').trans_lt (transferLocation hS e hLam z').2

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.transferLocation_leaf
