module
public import PfaffSignedCurve14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.SurfaceSigns Uniform.Capture14 Uniform.AffineCuts14
variable {I J : Type} {b : Bool} {n : ℕ}
def PieceCover {X : Type} [TopologicalSpace X] (K : ℕ) (S : Set X) :=
  ∃Q : Fin K→Set X,(∀j,IsPreconnected (Q j)) ∧ S=⋃j,Q j
def colours (F : J→ℝ→ℝ) (t : ℝ) : J→Fin 3 := fun j=>sgn3 (F j t)
def coloured (g : ℝ→Space n) (F : J→ℝ→ℝ) (s : J→Fin 3) (a d : ℝ) : Set (Space n) :=
  if a=d then {z|colours F a=s ∧ z=g a} else g '' region F a d s
theorem coloured_connected (g : ℝ→Space n) (F : J→ℝ→ℝ) (s : J→Fin 3) (a d : ℝ)
    (hg : ContinuousOn g (Ioo a d))
    (hf : ∀j,MonotoneOn (F j) (Ioo a d) ∨ AntitoneOn (F j) (Ioo a d)) :
    IsPreconnected (coloured g F s a d) := by
  unfold coloured;split
  · apply Set.Subsingleton.isPreconnected
    exact fun z hz y hy=>hz.2.trans hy.2.symm
  exact (region_connected F a d s hf).image g (hg.mono (fun _ hz=>hz.1))

def accepted (g : ℝ→Space n) (F : J→ℝ→ℝ) (P : ℝ→Prop) (A : (J→Fin 3)→Prop) :=
  {z|∃t,unit t ∧ P t ∧ A (colours F t) ∧ g t=z}

/-- Simultaneous **all sign cells**, not merely thin images or zero sets:
any Boolean predicate on the complete sign vector has uniformly boundedly
many connected witness pieces. No graph is assumed to cross another graph
transversely. -/
theorem curve_pieces [Fintype I] [Fintype J] (u : Scalar b) (E : J→Bool)
    {X Y : J→(I→ℝ)→ℝ→ℝ} (hx : ∀j,MapR b (X j)) (hy : ∀j,MapR b (Y j))
    {g : (I→ℝ)→ℝ→Space n} (hg : Curve b g)
    {P : (I→ℝ)→ℝ→Prop} (hp : Uniform.Test b P) :
    ∃K,∀x (A : (J→Fin 3)→Prop),PieceCover K (accepted (g x)
      (fun j t=>level (E j) (X j x t) (Y j x t)) (P x) A) := by
  classical
  let F := fun j x t=>level (E j) (X j x t) (Y j x t)
  let R := fun x t => ContinuousAt (g x) t ∧ ∀j,ordered (F j) x t
  have hr : Away (fun x t=>P x t → unit t → R x t) := by
    obtain ⟨K,H⟩ := (Away.all fun j=>regular (F:=fun x t=>g x t j) u (hg j)).both (Away.all fun j=>ordered_level u (E j) (hx j) (hy j))
    refine ⟨K,fun x=>?_⟩
    obtain ⟨s,hs,he⟩ := H x
    exact ⟨s,hs,fun t ht _ _=>⟨continuousAt_pi.mpr (fun j=>((he t ht).1 j).continuousAt),(he t ht).2⟩⟩
  obtain ⟨L,cov⟩ := time_cells u hp hr
  let e := Fintype.equivFin (Fin L × (J→Fin 3))
  refine ⟨Fintype.card (Fin L × (J→Fin 3)),fun x A=>?_⟩
  obtain ⟨a,d,C⟩ := cov x
  let T := fun i : Fin L × (J→Fin 3) =>
    if GoodTime (P x) (R x) (a i.1) (d i.1) ∧ A i.2
    then coloured (g x) (fun j=>F j x) i.2 (a i.1) (d i.1) else ∅
  refine ⟨fun j=>T (e.symm j),fun j=>?_,?_⟩
  · obtain ⟨i,s⟩ := e.symm j
    dsimp [T];split
    · rename_i h
      rcases h.1 with ⟨eq,hu,ha⟩|⟨_,_,_,H⟩
      · rw [coloured,ite_eq_left eq]
        exact Set.Subsingleton.isPreconnected (fun _ h _ k=>h.2.trans k.2.symm)
      apply coloured_connected
      · exact fun t ht => (H t ht).2.1.continuousWithinAt
      exact fun j=>ordered_mono (fun z hz=>(H z hz).2.2 j)
    exact isPreconnected_empty
  ext z
  constructor
  · rintro ⟨t,hu,pa,accept,rfl⟩
    obtain ⟨i,good,v,hv,hit⟩ := C t hu pa
    let s := colours (fun j=>F j x) t
    apply mem_iUnion.mpr
    refine ⟨e (i,s),?_⟩
    rw [e.symm_apply_apply]
    change g x t∈T (i,s)
    simp only [T,good,show A s from accept,and_self,ite_true,coloured]
    split
    · rename_i eq
      have he : a i=t := by simpa [AffineCuts14.affine,eq] using hit
      rw [he];exact ⟨rfl,rfl⟩
    · rename_i ne
      have lt := (good.resolve_left (fun e=>ne e.1)).2.1
      exact ⟨t,⟨hit ▸ affine_inside lt hv,fun j=>rfl⟩,rfl⟩
  intro hz
  obtain ⟨j,h⟩ := mem_iUnion.mp hz
  rcases ej : e.symm j with ⟨i,s⟩
  rw [ej] at h
  dsimp only [T] at h
  split at h
  · rename_i ok
    rcases ok with ⟨good,acc⟩
    rcases good with ⟨eq,hu,pa⟩|⟨ha,ad,hd,H⟩
    · rw [coloured,ite_eq_left eq] at h
      exact ⟨a i,hu,pa,h.1.symm ▸ acc,h.2.symm⟩
    rw [coloured,ite_eq_right ad.ne] at h
    obtain ⟨v,⟨hv,eq⟩,rfl⟩ := h
    have eqc : colours (fun j=>F j x) v=s := funext eq
    exact ⟨v,⟨ha.trans_lt hv.1,hv.2.trans_le hd⟩,(H v hv).1,eqc.symm ▸ acc,rfl⟩
  exact h.elim
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
