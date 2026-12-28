import ExtensionZFC1636

/-! Von Neumann ordinals, with transitivity also on mixed members. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)
    {a b : Ordinal.{0}} {p : A}

abbrev oname (a : Ordinal.{0}) : Name A := check (ordPreset a)

theorem ord_in (h : a < b) : p ≤ mem (oname a) (oname b) := by
  rw [oname,oname,checkedRoster_mem]
  let i := Ordinal.ToType.mk (o := b) ⟨a,h⟩
  have e : i.toOrd = ⟨a,h⟩ := Ordinal.ToType.mk.symm_apply_apply _
  exact le_iSup_of_le i (by rw [ordLabel,e];exact reflN)

theorem ord_out (h : ¬a < b) : mem (oname a) (oname b) ≤ (⊥ : A) := by
  rw [oname,oname,checkedRoster_mem]
  refine iSup_le fun i => ?_
  rw [ordLabel,check_beq,le_bot_iff,ite_eq_right]
  intro e
  apply h
  rw [ordPreset_inj e]
  exact i.toOrd.property

theorem ordinal_mem : ordinal U a ∈ ordinal U b ↔ a < b := by
  exact ⟨fun h => by_contra fun hn => U.bot (U.up (ord_out hn) h),
    fun h => U.up (ord_in h) U.top⟩

theorem on_ord {f : Name A → A} (h : Stable f) (b : Ordinal.{0})
    (g : ∀ a, a < b → p ≤ f (oname a)) {x : Name A}
    (hx : p ≤ mem x (oname b)) : p ≤ f x := by
  have q := le_inf (le_refl p) hx
  rw [oname,checkedRoster_mem,inf_iSup_eq] at q
  exact q.trans (iSup_le fun i => h.move (revN inf_le_right)
    (inf_le_left.trans (g _ i.toOrd.property)))

def Trans {U : Ultra A} (x : Obj U) := ∀ y ∈ x, Sub y x
def IsOrd {U : Ultra A} (x : Obj U) := Trans x ∧ ∀ y ∈ x, Trans y

def transB (x : Name A) := ⨅ y : Name A, mem y x ⇨ ⨅ z : Name A, mem z y ⇨ mem z x
theorem trans_stable : Stable (transB (A := A)) :=
  Stable.all fun y => (Stable.has y).imp (Stable.all fun z => (Stable.const _).imp (Stable.has z))

theorem trans_iff (x : Name A) : Trans (obj U x) ↔ U.holds (transB x) := by
  unfold Trans transB
  refine all_iff U ((Stable.inside x).imp (Stable.all fun z =>
    (Stable.has z).imp (Stable.const _))) fun y => ?_
  rw [implies,mem_obj,bAll y (Stable.inside x)]
  exact imp_congr_right fun _ => sub_obj U y x

theorem ord_trans (a : Ordinal.{0}) : p ≤ transB (oname a) := by
  refine le_iInf fun y => le_himp_iff.mpr ?_
  exact on_ord (Stable.all fun z => (Stable.has z).imp (Stable.const (mem z (oname a)))) a
    (fun b hb => le_iInf fun z => le_himp_iff.mpr
      (on_ord (Stable.inside (oname a)) b (fun _ hc => ord_in (hc.trans hb)) inf_le_right))
    inf_le_right

theorem is_ordinal (a : Ordinal.{0}) : IsOrd (ordinal U a) := by
  refine ⟨(trans_iff U _).mpr (U.up (ord_trans a) U.top),fun y hy => ?_⟩
  obtain ⟨x,rfl⟩ := onto U y
  exact (trans_iff U _).mpr (U.up (on_ord trans_stable a (fun b _ => ord_trans b)
    (x := x) le_rfl) hy)

end IU.Model1636.Extension
