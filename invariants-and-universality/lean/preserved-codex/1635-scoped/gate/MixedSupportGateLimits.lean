import MixedSupportGates

/-! Exact limits of the owner's local iteration. Unlike the outer product
the local support of the glued thread must have size below ν. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace MixedSupport.Gate
open Set Order Cardinal Ordinal EastonGround EastonBV EastonBV.Name LockedRows ShelahActual IU1635
open DeltaCount (Stage)
variable {θ ν : Cardinal.{u}} (g : Gates θ ν)
variable {J : Type u} [Nonempty J] (A : J → Set (Stage θ))
    (hA : ∀ j, IsLowerSet (A j)) (p : ∀ j, g.OrderAt (A j))

/-- Compatibility on all overlaps, including the common prep and host. -/
def CompatibleThread : Prop :=
  ∀ j k, read g ((hA j).inter (hA k)) (p j) =
    read g ((hA j).inter (hA k)) (p k)

omit [Nonempty J] in
theorem thread_entries (q : g.OrderAt (⋃ j, A j)) (hq : ∀ j, read g (hA j) q = p j) :
    q.val.2.entries = ⋃ j, (p j).val.2.entries := by
  ext z
  rw [mem_iUnion]
  constructor
  · intro hz
    obtain ⟨j,hj⟩ := mem_iUnion.1 (q.property.1 _ hz)
    exact ⟨j,by rw [← hq j]; exact ⟨hz,hj⟩⟩
  · rintro ⟨j,hj⟩
    rw [← hq j] at hj
    exact hj.1

/-- Covers arbitrary limit cofinalities with an explicit necessary and sufficient
support condition. A family with small cofinal support need not stabilize. -/
theorem limit_iff (coh : CompatibleThread g A hA p) :
    (∃! q : g.OrderAt (⋃ j, A j), ∀ j, read g (hA j) q = p j) ↔
      #(⋃ j, (p j).val.2.entries) < ν := by
  constructor
  · rintro ⟨q,hq,_⟩
    rw [← thread_entries g A hA p q hq]
    exact q.val.2.small
  intro small
  let j₀ : J := Classical.choice inferInstance
  let a := (p j₀).val.1
  let d : Data θ ν := ⟨(p j₀).val.2.graph,⋃ j, (p j).val.2.entries,small⟩
  have heads (j : J) : a = (p j).val.1 ∧ d.graph = (p j).val.2.graph := by
    have he := congrArg Subtype.val (coh j₀ j)
    have e₁ := congrArg Prod.fst he
    have e₂ := congrArg (fun x => x.2.graph) he
    exact ⟨e₁,e₂⟩
  have agree (j : J) : keep (A j) d = (p j).val.2 := by
    refine data_ext (heads j).2 ?_
    intro i b
    constructor
    · rintro ⟨he,hi⟩
      obtain ⟨k,hk⟩ := mem_iUnion.1 he
      have hk' : (i,b) ∈ (read g ((hA k).inter (hA j)) (p k)).val.2.entries :=
        ⟨hk,(p k).property.1 _ hk,hi⟩
      rw [coh k j] at hk'
      exact hk'.1
    · intro he
      exact ⟨mem_iUnion.2 ⟨j,he⟩,(p j).property.1 _ he⟩
  have dom : ∀ z ∈ d.entries, z.1 ∈ ⋃ j, A j := by
    intro z hz
    obtain ⟨j,hj⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨j,(p j).property.1 _ hj⟩
  have legal : g.Legal a d := by
    intro i b hb
    obtain ⟨j,hj⟩ := mem_iUnion.1 (dom _ hb)
    have hc : cut i d = cut i (p j).val.2 :=
      (cut_keep (hA j) hj d).symm.trans (congrArg (cut i) (agree j))
    have atj (c) (h : (i,c) ∈ d.entries) : (i,c) ∈ (p j).val.2.entries := by
      rw [← agree j]
      exact ⟨h,hj⟩
    rw [(heads j).1,hc]
    have hy := (p j).property.2 i b (atj b hb)
    exact ⟨hy.1,fun c h => hy.2 c (atj c h)⟩
  let q : g.OrderAt (⋃ j, A j) := ⟨(a,d),dom,legal⟩
  refine ⟨q,fun j => Subtype.ext (Prod.ext (heads j).1 (agree j)),?_⟩
  intro r hr
  have hh := congrArg Subtype.val (hr j₀)
  have h₁ := congrArg Prod.fst hh
  have h₂ := congrArg (fun x => x.2.graph) hh
  refine Subtype.ext (Prod.ext h₁ (data_ext h₂ ?_))
  intro i b
  exact Set.ext_iff.1 (thread_entries g A hA p r hr) _

theorem small_limit (hν : ν.IsRegular) (hJ : #J < ν) (coh : CompatibleThread g A hA p) :
    ∃! q : g.OrderAt (⋃ j, A j), ∀ j, read g (hA j) q = p j :=
  (limit_iff g A hA p coh).2 ((card_iUnion_lt_iff_forall_of_isRegular hν hJ).2
    (fun j => (p j).val.2.small))

end MixedSupport.Gate
