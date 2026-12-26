import Interpolation1631

/-! §16.3.1, lines 3155–3162. Ascent of one whole list. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1631
open Cardinal EastonBV EastonBV.Name IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

def groundArray (B : Type u) [CompleteBooleanAlgebra B] (a : I → Color κ) : Name B :=
  graph (fun i => checked B (a i))

theorem groundArray_typed (B : Type u) [CompleteBooleanAlgebra B] (a : I → Color κ) :
    typed I κ (groundArray B a) = ⊤ :=
  graph_typed _ (fun i => checkedRoster_mem_at κ.ord (a i))

theorem groundArray_read (B : Type u) [CompleteBooleanAlgebra B] (a : I → Color κ) (i : I) :
    beq (Raw.read (groundArray B a) i) (checked B (a i)) = ⊤ :=
  graph_read _ _

def codes (h : #(Index B (Color κ)) = κ) : Color κ ≃ Index B (Color κ) :=
  (Cardinal.eq.mp ((mk_ord_toType κ).trans h.symm)).some

namespace System
variable {S : System.{u}} {τ : Ordinal.{u}}
variable (d : Color κ) (e : Color κ ≃ Index B (Color κ)) (L : τ.ToType → S.Rules κ)

def ascEntry (k : τ.ToType × S.decoder) : Name B :=
  interpolate d (fun a => e (L k.1 k.2 a))

def ascList : Name B := graph (ascEntry d e L)

theorem ascList_typed : S.listType κ τ (ascList d e L) = ⊤ := by
  refine top_unique (le_inf (Raw.family_graph (ascEntry d e L)).1.ge ?_)
  exact le_iInf fun j => le_iInf fun k =>
    (interpolate_typed d (fun a => e (L j k a)) _ (graph_read (ascEntry d e L) (j,k))).ge

/-- The same ground labels work. A target that is typed only below p
is first filled in off p, separately at each entry. -/
theorem ascList_cover (hL : covers L) {p : B} {A : Name B} (ha : p ≤ typed S.Entry κ A) :
    ∃ (j : τ.ToType) (f : S.Labels κ),
      p ≤ S.witness κ (ascList d e L) A j (groundArray B f) := by
  let a : S.Target κ := fun x => e.symm (array d ha x)
  obtain ⟨j, f, hf⟩ := hL a
  refine ⟨j, f, le_inf (le_top.trans (groundArray_typed B f).ge) (le_iInf fun x => ?_)⟩
  let t := fun i => f (S.key x i)
  have hval : e (L j x.1 t) = array d ha x := by
    change e (L j x.1 (fun i => f (S.key x i))) = _
    rw [← hf x]
    exact e.apply_symm_apply _
  have hout : p ≤ beq (denote (e (L j x.1 t))) (Raw.read A x) := by
    rw [hval, beq_symm]
    exact array_at d ha x
  have hdec := (graph_read (ascEntry d e L) (j,x.1)).ge.trans_eq (beq_symm _ _)
  exact transport (le_top.trans hdec)
    (fun i => le_top.trans ((groundArray_read B f (S.key x i)).ge.trans_eq (beq_symm _ _)))
    hout (le_top.trans (interpolate_ground d (fun b => e (L j x.1 b)) t).ge)

theorem ascList_top (hL : covers L) : S.coversTruth κ τ (ascList d e L) = ⊤ := by
  refine top_unique (le_inf (ascList_typed d e L).ge (le_iInf fun A => le_himp_iff.mpr ?_))
  obtain ⟨j, f, hf⟩ := ascList_cover d e L hL (A := A) le_rfl
  exact le_iSup_of_le j (le_iSup_of_le (groundArray B f) (inf_le_right.trans hf))

theorem ascent (hκ : ℵ₀ ≤ κ) (h : #(Index B (Color κ)) = κ)
    (hg : S.ground κ τ) : S.listTruth B κ τ = ⊤ := by
  obtain ⟨M,hM⟩ := hg
  exact top_unique (le_iSup_of_le (ascList (zeroColor hκ) (codes h) M)
    (ascList_top _ _ _ hM).ge)

end System
end IU1631

#print axioms IU1631.System.ascList_cover
#print axioms IU1631.System.ascent
