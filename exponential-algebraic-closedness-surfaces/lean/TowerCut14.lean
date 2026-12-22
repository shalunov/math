module
public import OpenTowerInv14
@[expose] public section
noncomputable section
open Set Filter Topology Function Polynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff

def ThinOn {S : Type} (I : S→Set ℝ) (p : S→ℝ→Prop) :=
  ∃B,∀x,interior {t|t∈I x ∧ p x t}=∅→Size (fun t=>t∈I x ∧ p x t) B

theorem thin_congr {S : Type} {I : S→Set ℝ} {p q : S→ℝ→Prop}
    (eq : ∀x t,t∈I x→(p x t ↔ q x t)) (h : ThinOn I p) : ThinOn I q := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,fun x he=>?_⟩
  have h' (t) : (t∈I x ∧ p x t) ↔ (t∈I x ∧ q x t) := and_congr_right (eq x t)
  simpa only [h'] using hB x (by simpa only [h'] using he)

def sideInterval {E : Finset ℝ} (e : E→Bool) : Set ℝ :=
  ⋂j:E, if e j then Ioi (j:ℝ) else Iio (j:ℝ)

theorem side_open {E : Finset ℝ} (e : E→Bool) : IsOpen (sideInterval e) := by
  apply isOpen_iInter_of_finite;intro j;split <;> first | exact isOpen_Ioi | exact isOpen_Iio

theorem side_convex {E : Finset ℝ} (e : E→Bool) : Convex ℝ (sideInterval e) := by
  apply convex_iInter;intro j;split <;> first | exact convex_Ioi _ | exact convex_Iio _

theorem side_disjoint {E : Finset ℝ} {e : E→Bool} {t : ℝ} (h : t∈sideInterval e) : t∉E := by
  intro yes
  have h' := mem_iInter.mp h ⟨t,yes⟩
  split at h' <;> exact (lt_irrefl t h')

theorem side_covers (E : Finset ℝ) {t : ℝ} (h : t∉E) : ∃e:E→Bool,t∈sideInterval e := by
  classical
  refine ⟨fun j=>decide (j.val<t),mem_iInter.mpr (fun j=>?_)⟩
  by_cases lt : j.val<t
  · simp [lt]
  have ne : t≠j.val := fun e=>h (e ▸ j.property)
  simpa [lt] using lt_of_le_of_ne (le_of_not_gt lt) ne

namespace OpenTower
variable {S A : Type} [CommRing A] (T : OpenTower S A)
def ZeroParam (h : A) := {x : S // ∀t∈T.dom x,T.v h x t=0}
def zeroTower (h : A) : OpenTower (T.ZeroParam h) A :=
  T.restrict Subtype.val (fun x=>T.dom x.val) (fun _=>T.isOpen _) (fun _=>T.convex _) (fun _=>Subset.rfl)

structure FreeParam (h : A) where
  x : S
  I : Set ℝ
  io : IsOpen I
  cv : Convex ℝ I
  sub : I ⊆ T.dom x
  nz : ∀t∈I,T.v h x t≠0

def freeTower (h : A) : OpenTower (T.FreeParam h) A :=
  T.restrict FreeParam.x FreeParam.I FreeParam.io FreeParam.cv FreeParam.sub

/-- Finite roots themselves never require an analytic extension. On their
complement there are uniformly finitely many open interval pieces, while an
identically-zero coefficient is handled once on its own parameter class. -/
theorem split_cut (h : A) (p : S→ℝ→Prop)
    (atZero : ThinOn (T.zeroTower h).dom (fun x t=>p x.val t))
    (away : ThinOn (T.freeTower h).dom (fun x t=>p x.x t)) : ThinOn T.dom p := by
  classical
  obtain ⟨Z,hZ⟩ := atZero
  obtain ⟨M,hM⟩ := away
  obtain ⟨K,hK⟩ := T.uniform h
  refine ⟨Z+K+2^K*M,fun x he=>?_⟩
  by_cases z : ∀t∈T.dom x,T.v h x t=0
  · exact (hZ ⟨x,z⟩ he).mono (by omega)
  push Not at z
  let E := (finite_cut (hK x z)).toFinset
  have mem (t) : t∈E ↔ t∈T.dom x ∧ T.v h x t=0 := by simp [E,v]
  have card : E.card≤K := hK x z E (fun t ht=>(mem t).mp ht)
  let U : (E→Bool)→T.FreeParam h := fun e=>⟨x,T.dom x∩sideInterval e,(T.isOpen x).inter (side_open e),
    (T.convex x).inter (side_convex e),inter_subset_left,fun t ht hh=>side_disjoint ht.2 ((mem t).mpr ⟨ht.1,hh⟩)⟩
  have part (e:E→Bool) : Size (fun t=>t∈(U e).I ∧ p x t) M := by
    apply hM (U e)
    exact subset_empty_iff.mp (he ▸ interior_mono (fun _ ht=>⟨(U e).sub ht.1,ht.2⟩))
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
