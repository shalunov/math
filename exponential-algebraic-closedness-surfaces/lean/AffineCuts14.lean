module
public import LocalHorizontalCap14
public import ManyIteration14
public import LeafTables14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.AffineCuts14
open Geo SurfaceCount Trace14 Capture14
def affine (a d s : ℝ) := a+(d-a)*s
def GoodTime (P Q : ℝ→Prop) (a d : ℝ) :=
  (a=d ∧ unit a ∧ P a) ∨ (0≤a ∧ a<d ∧ d≤1 ∧ ∀s∈Ioo a d,P s ∧ Q s)

theorem affine_inside {a d u : ℝ} (h : a<d) (hu : unit u) : affine a d u∈Ioo a d := by
  dsimp [affine];constructor
  · linarith [mul_pos (sub_pos.mpr h) hu.1]
  linarith [mul_lt_mul_of_pos_left hu.2 (sub_pos.mpr h)]
theorem affine_onto {a d t : ℝ} (ht : t∈Ioo a d) : ∃u,unit u ∧ affine a d u=t := by
  have h : 0<d-a := sub_pos.mpr (ht.1.trans ht.2)
  refine ⟨(t-a)/(d-a),⟨div_pos (sub_pos.mpr ht.1) h,(div_lt_one h).mpr (by linarith [ht.2])⟩,?_⟩
  dsimp [affine];field_simp;ring

/-- The full open unit interval is covered, including the genuinely bad
horizontal parameters as constant clocks. All transcendental dependence is
in the global off-exception statements: the clocks here are just affine. -/
theorem time_cells {I : Type} [Fintype I] (un : Scalar b) {P Q : (I→ℝ)→ℝ→Prop}
    (hp : Test b P) (hQ : Away (fun x t=>P x t → unit t → Q x t)) :
    ∃L,∀x,∃ a d : Fin L→ℝ, ∀t,unit t→P x t→
      ∃i, GoodTime (P x) (Q x) (a i) (d i) ∧ ∃s,unit s ∧ affine (a i) (d i) s=t := by
  classical
  obtain ⟨K,H⟩ := (cuts un hp).both hQ
  refine ⟨(K+2)*(K+2),fun x=>?_⟩
  obtain ⟨S,hS,out⟩ := H x
  let z := insert (0:ℝ) (insert 1 S)
  have hz : z.card ≤ K+2 :=
    (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (Nat.succ_le_succ hS)))
  let e := Fintype.equivFin (↥z × ↥z)
  let N := Fintype.card (↥z × ↥z)
  have hN : N≤(K+2)*(K+2) := by simpa [N] using Nat.mul_le_mul hz hz
  let cell (i : Fin ((K+2)*(K+2))) : ℝ×ℝ := if h : i.val<N then
    ((e.symm ⟨i.val,h⟩).1.val,(e.symm ⟨i.val,h⟩).2.val) else (0,0)
  have pick (a d : ℝ) (ha:a∈z) (hd:d∈z) : ∃i,cell i=(a,d) := by
    let v : ↥z × ↥z := (⟨a,ha⟩,⟨d,hd⟩)
    refine ⟨(e v).castLE hN,?_⟩
    dsimp only [cell,Fin.val_castLE]
    rw [dite_eq_left (e v).isLt]
    change ((e.symm (e v)).1.val,(e.symm (e v)).2.val)=(a,d)
    rw [e.symm_apply_apply]
  refine ⟨fun i=>(cell i).1,fun i=>(cell i).2,fun t ht ha=>?_⟩
  by_cases mem:t∈z
  · obtain ⟨i,ei⟩ := pick t t mem mem
    refine ⟨i,?_⟩
    simp only [ei]
    exact ⟨Or.inl ⟨rfl,ht,ha⟩,1/2,by norm_num [unit],by simp [affine]⟩
  have z0 : (0:ℝ)∈z := by simp [z]
  have z1 : (1:ℝ)∈z := by simp [z]
  obtain ⟨a,⟨ha',hat⟩,hm⟩ := ((z.finite_toSet.inter_of_left (Iio t)).isCompact).exists_isGreatest ⟨0,z0,ht.1⟩
  obtain ⟨d,⟨hd',hdt⟩,hn⟩ := ((z.finite_toSet.inter_of_left (Ioi t)).isCompact).exists_isLeast ⟨1,z1,ht.2⟩
  have left : 0≤a := hm ⟨z0,ht.1⟩
  have right : d≤1 := hn ⟨z1,ht.2⟩
  have hh (s) (hs:s∈Ioo a d) := out s (by
    intro hv
    have hvz : s∈z := by simp [z,hv]
    rcases lt_trichotomy s t with hl|rfl|hr
    · exact hs.1.not_ge (hm ⟨hvz,hl⟩)
    · exact mem hvz
    exact hs.2.not_ge (hn ⟨hvz,hr⟩))
  have allP := (fixed (P:=P) (x:=x) (fun v hv=>(hh v hv).1)).resolve_right (fun no=>no t ⟨hat,hdt⟩ ha)
  obtain ⟨i,ei⟩ := pick a d ha' hd'
  refine ⟨i,?_⟩
  simp only [ei]
  exact ⟨Or.inr ⟨left,hat.trans hdt,right,fun v hv=>⟨allP v hv,(hh v hv).2 (allP v hv) ⟨left.trans_lt hv.1,hv.2.trans_le right⟩⟩⟩,affine_onto ⟨hat,hdt⟩⟩

end EAC.ResultI.Count.HP.Uniform.AffineCuts14
