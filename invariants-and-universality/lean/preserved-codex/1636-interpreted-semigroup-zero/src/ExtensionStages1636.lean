import ExtensionOrder1636

/-! Internal bounded quantifiers over checked ordinals. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name IU1632 DeltaCount Order
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A) {p : A}
    {κ : Cardinal.{0}} {f : Name A → A}

abbrev tag (i : Stage κ) : Name A := check (ordLabel κ.ord i)
theorem tag_mem (i : Stage κ) : p ≤ mem (tag i) (oname κ.ord) := (ordinal_list _).entry i

theorem stage_lt {i j : Stage κ} : i.toOrd.val < j.toOrd.val ↔ i < j :=
  Ordinal.ToType.mk.symm.lt_iff_lt

theorem tag_in {i j : Stage κ} (h : i < j) : p ≤ mem (tag i) (tag j) :=
  ord_in (stage_lt.mpr h)

theorem tag_out {i j : Stage κ} (h : ¬i < j) : mem (tag i) (tag j) ≤ (⊥ : A) :=
  ord_out (mt stage_lt.mp h)

theorem all_stage (κ : Cardinal.{0}) {Q : Obj U → Prop} (h : Stable f)
    (e : ∀ x, Q (obj U x) ↔ U.holds (f x)) :
    (∀ x ∈ card U κ, Q x) ↔ U.holds (⨅ i : Stage κ, f (tag i)) := by
  rw [card,ordinal,check_ordPreset,forall_mem U _ h e]
  simp only [idx,item,weight,top_himp,tag]

theorem some_stage (κ : Cardinal.{0}) {Q : Obj U → Prop} (h : Stable f)
    (e : ∀ x, Q (obj U x) ↔ U.holds (f x)) :
    (∃ x ∈ card U κ, Q x) ↔ U.holds (⨆ i : Stage κ, f (tag i)) := by
  rw [card,ordinal,check_ordPreset,exists_mem U _ h e]
  simp only [idx,item,weight,top_inf_eq,tag]

theorem bounded (h : Stable f) {z : Stage κ}
    (g : ∀ i : Stage κ, i < z → p ≤ f (tag i)) {x : Name A} (hx : p ≤ mem x (tag z)) :
    p ≤ f x := by
  refine on_ord h z.toOrd.val (fun a ha => ?_) hx
  let i := Ordinal.ToType.mk (o := κ.ord) ⟨a,ha.trans z.toOrd.property⟩
  have e : i.toOrd = ⟨a,ha.trans z.toOrd.property⟩ := Ordinal.ToType.mk.symm_apply_apply _
  have l : i < z := stage_lt.mp (by rw [e];exact ha)
  simpa only [tag,ordLabel,e] using g i l

def Nonzero {U : Ultra A} (z : Obj U) := ∃ a, a ∈ z
def nzB (z : Name A) := ⨆ a, mem a z
theorem nz_iff (z : Name A) : Nonzero (obj U z) ↔ U.holds (nzB z) :=
  ex_iff U (Stable.inside _) fun _ => Iff.rfl

def Cofinal {U : Ultra A} (z C : Obj U) := ∀ a ∈ z, ∃ x ∈ z, a ∈ x ∧ x ∈ C
def riseB (z C a : Name A) := ⨆ x : Name A, mem x z ⊓ (mem a x ⊓ mem x C)
def cofB (z C : Name A) := ⨅ a : Name A, mem a z ⇨ riseB z C a
theorem rise_stable (z C : Name A) : Stable (riseB z C) :=
  Stable.any fun _ => (Stable.const _).and ((Stable.inside _).and (Stable.const _))

theorem cof_stable (C : Name A) : Stable (fun z => cofB z C) :=
  Stable.all fun a => (Stable.has a).imp (Stable.any fun _ => (Stable.has _).and (Stable.const _))

theorem cof_iff (z C : Name A) :
    Cofinal (obj U z) (obj U C) ↔ U.holds (cofB z C) := by
  unfold Cofinal cofB
  refine all_iff U ((Stable.inside z).imp (rise_stable z C)) fun a => ?_
  rw [mem_obj,implies]
  refine imp_congr_right fun _ => ex_iff U
    ((Stable.inside z).and ((Stable.has a).and (Stable.inside C))) fun x => ?_
  rw [mem_obj,mem_obj,mem_obj,both,both]

def Limit {U : Ultra A} (z : Obj U) := Nonzero z ∧ Cofinal z z
def limitB (z : Name A) := nzB z ⊓ cofB z z
theorem limit_stable : Stable (limitB (A := A)) :=
  (Stable.any fun x => Stable.has x).and (Stable.all fun a => (Stable.has a).imp
    (Stable.any fun x => (Stable.has x).and ((Stable.const _).and (Stable.has x))))
theorem limit_iff (z : Name A) : Limit (obj U z) ↔ U.holds (limitB z) := by
  rw [Limit,limitB,both,nz_iff,cof_iff]

theorem tag_limit {z : Stage κ} (hz : IsSuccLimit z.toOrd.val) : p ≤ limitB (tag z) := by
  obtain ⟨b,hb⟩ := not_isMin_iff.mp hz.not_isMin
  refine le_inf (le_iSup_of_le (oname b) (ord_in hb)) (le_iInf fun a => le_himp_iff.mpr ?_)
  refine on_ord (rise_stable (tag z) (tag z)) z.toOrd.val (fun i hi => ?_) inf_le_right
  exact le_iSup_of_le (oname (succ i)) (le_inf (ord_in (hz.succ_lt hi))
    (le_inf (ord_in (lt_succ i)) (ord_in (hz.succ_lt hi))))
end IU.Model1636.Extension
