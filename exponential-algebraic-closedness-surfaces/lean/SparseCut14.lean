module
public import ScalarCompiler14
@[expose] public section
noncomputable section
open Set Filter Topology Function Polynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
def SparseOn {S : Type} (I:S→Set ℝ) (p:S→ℝ→Prop) := ∃N,∀x,Size (fun t=>t∈I x ∧ p x t) N

theorem sparse_congr {S : Type} {I : S→Set ℝ} {p q : S→ℝ→Prop}
    (eq:∀x t,t∈I x→(p x t↔q x t)) (h:SparseOn I p) : SparseOn I q := by
  obtain ⟨B,hB⟩:=h
  exact ⟨B,fun x M hm=>hB x M (fun t ht=>⟨(hm t ht).1,(eq x t (hm t ht).1).mpr (hm t ht).2⟩)⟩

namespace OpenTower
variable {S A : Type} [CommRing A] (T:OpenTower S A)
theorem sparse_cut (h : A) (p : S→ℝ→Prop)
    (atZero : SparseOn (T.zeroTower h).dom (fun x t=>p x.val t))
    (away : SparseOn (T.freeTower h).dom (fun x t=>p x.x t)) : SparseOn T.dom p := by
  classical
  obtain ⟨Z,hZ⟩ := atZero
  obtain ⟨M,hM⟩ := away
  obtain ⟨K,hK⟩ := T.uniform h
  refine ⟨Z+K+2^K*M,fun x=>?_⟩
  by_cases z : ∀t∈T.dom x,T.v h x t=0
  · exact (hZ ⟨x,z⟩).mono (by omega)
  push Not at z
  let E := (finite_cut (hK x z)).toFinset
  have mem (t) : t∈E ↔ t∈T.dom x ∧ T.v h x t=0 := by simp [E,v]
  have card : E.card≤K := hK x z E (fun t ht=>(mem t).mp ht)
  let U : (E→Bool)→T.FreeParam h := fun e=>⟨x,T.dom x∩sideInterval e,(T.isOpen x).inter (side_open e),
    (T.convex x).inter (side_convex e),inter_subset_left,fun t ht hh=>side_disjoint ht.2 ((mem t).mpr ⟨ht.1,hh⟩)⟩
  have part (e:E→Bool) : Size (fun t=>t∈(U e).I ∧ p x t) M := by
    exact hM (U e)
  have rest : Size (fun t=>t∈T.dom x ∧ p x t ∧ t∉E) (Fintype.card (E→Bool)*M) := by
    apply Size.cover (fun e t=> t∈(U e).I ∧ p x t) _ part
    rintro t ⟨ht,hp,hn⟩; obtain ⟨e,et⟩ := side_covers E hn
    exact ⟨e,⟨ht,et⟩,hp⟩
  have ins : Size (fun t=>t∈E) E.card := fun s hs=>Finset.card_le_card hs
  have comb : Size (fun t=>t∈T.dom x ∧ p x t) (E.card+(Fintype.card (E→Bool)*M)) :=
    ins.combine rest (fun t ht=>by by_cases hm:t∈E <;> simp [hm,ht.1,ht.2])
  apply comb.mono
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  have := Nat.mul_le_mul_right M (Nat.pow_le_pow_right (n:=2) (by decide) card)
  omega
end OpenTower
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
