import AbelianArrows1639

/-! A single internal abelian host below any condition forcing all
members of the variety to commute. Works for arbitrary Boolean algebras
with arbitrary new guests and new equation sets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
namespace IU1639.NamedGroup.Abelian
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]
    {K : Fiber κ B} {p q r : B} {i : Slot κ}

open IU1632

theorem same_mix {I : Type u} (d : Index B I) (f : I → B) (i : I) :
    Same (d.piece i) (f i) (⨆ j, d.piece j ⊓ f j) := by
  refine le_antisymm (le_inf inf_le_left (le_iSup_of_le i le_rfl)) (le_inf inf_le_left ?_)
  rw [inf_iSup_eq]
  refine iSup_le fun j => ?_
  by_cases he : i = j
  · subst j
    exact inf_le_right.trans inf_le_right
  exact ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
    (d.apart he).le_bot).trans bot_le

theorem mix_table {I : Type u} (d : Index B I) (T : I → Table κ B) :
    ∃ H : Table κ B, ∀ i, Match (d.piece i) (T i) H :=
  ⟨(fun a => ⨆ j, d.piece j ⊓ (T j).1 a,fun b => ⨆ j, d.piece j ⊓ (T j).2 b),
    fun i => ⟨fun a => same_mix d (fun j => (T j).1 a) i,
      fun b => same_mix d (fun j => (T j).2 b) i⟩⟩

theorem global_host (hk : ℵ₀ ≤ κ) (V : ℕ → B) (hp : ⊥ < p)
    (ha : p ⊓ nonabelian κ V = ⊥) :
    ∃ H : Table κ B, p ≤ modelTest V H ∧
      ∀ A : Table κ B, p ⊓ modelTest V A ≤ ⨆ F, arrowTest A H F := by
  let I := {z : B × Table κ B // z.1 ≤ modelTest V z.2 ∧
    ∀ A : Table κ B, z.1 ⊓ modelTest V A ≤ ⨆ F, arrowTest A z.2 F}
  obtain ⟨q,-,-,T,hT⟩ := local_host hk V hp ha
  let : Nonempty I := ⟨⟨(q,T),hT⟩⟩
  have hs : p ≤ ⨆ i : I, i.val.1 := by
    by_contra hn
    have he := positive_difference hn
    obtain ⟨r,hr,hrp,H,hH⟩ := local_host hk V he (bot_unique
      ((inf_le_inf_right _ inf_le_left).trans_eq ha))
    have hl : r ≤ ⨆ i : I, i.val.1 := le_iSup_of_le ⟨(r,H),hH⟩ le_rfl
    exact hr.not_ge ((le_inf hl (hrp.trans inf_le_right)).trans_eq inf_compl_eq_bot)
  obtain ⟨d,hd⟩ := Index.select _ hs
  obtain ⟨H,hH⟩ := mix_table d (fun i => i.val.2)
  refine ⟨H,split_join (le_top.trans d.total.ge) (fun i r hr hi =>
    ((hH i).model V).le hi (((le_inf hr hi).trans (hd i)).trans i.property.1)),fun A => ?_⟩
  refine split_join (le_top.trans d.total.ge) fun i r hr hi => ?_
  have he := le_inf ((le_inf (hr.trans inf_le_left) hi).trans (hd i)) (hr.trans inf_le_right)
  exact split_join (he.trans (i.property.2 A)) fun F _ ht hf =>
    le_iSup_of_le F (((hH i).target A F).le (ht.trans hi) hf)

end IU1639.NamedGroup.Abelian

namespace IU1639.NamedGroup
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p : B} {V : ℕ → B}

theorem exact_first (hk : ℵ₀ ≤ κ) (hp : ⊥ < p) (ha : p ⊓ nonabelian κ V = ⊥)
    (t : Bool) :
    IsLeast {q : Cardinal.{u} | Family t p κ V q} 1 ∧ number t p κ V = 1 := by
  suffices hl : IsLeast {q : Cardinal.{u} | Family t p κ V q} 1 from ⟨hl,hl.csInf_eq⟩
  obtain ⟨H,hm,hc⟩ := Abelian.global_host hk V hp ha
  refine ⟨⟨PUnit.{u+1},fun _ => H,mk_punit,fun _ => hm.trans inf_le_left,
    fun _ _ => hm,fun A => le_iSup_of_le PUnit.unit (hc A)⟩,fun _ hf => pos_budget hk hp hf⟩

end IU1639.NamedGroup
