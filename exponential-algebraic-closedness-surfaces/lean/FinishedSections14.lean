module
public import ClockedPlots14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.AffineCuts14
open Geo ManyRow14 ManyJet14 SurfaceCount SurfaceSigns Trace14 Capture14 Minor14
variable {I : Type} {b : Bool} {p n r B K C : ℕ}

theorem zero_bound (r B : ℕ) : JetBound r B (fun _ : Space p => (0:ℝ)) := by
  refine ⟨by simp,fun _ _=>0,?_,rfl,by simp⟩
  intro a ha x y hx hy t ht;simpa using hasDerivAt_const t (0:ℝ)
theorem empty_guard (M : Set (Space p→Space n)) (r K B : ℕ) :
    ExactGuard M r K B ∅ := ⟨0,fun _ _=>zero_bound r B,by simp⟩

theorem refine_guard [NeZero n] {M : Set (Space (p+1)→Space n)} {G : Space (p+1)→Space n}
    (h : Refines M (ManyRow14.budget p r) r r K C G) (hb : ∀u,cube u→inBox (G u)) :
    ExactGuard M r K C (G '' {u|cube u}) := by
  classical
  obtain ⟨L,hh⟩ := h
  let ok (i : Fin K) := State (ManyRow14.budget p r) r r C (L i) ∧ ∀u,cube u→inBox (L i u)
  let F (i : Fin K) := if ok i then L i else 0
  refine ⟨F,?_,?_⟩
  · intro i j;by_cases h:ok i
    · have hm : (p+1)*r+1≤ManyRow14.budget p r := by unfold ManyRow14.budget;rw [two_mul,Nat.mul_add];omega
      simpa [F,h] using (state_strong hm h.1 h.2 j).weak
    simpa [F,h] using (zero_bound (p:=p+1) r C)
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨i,hi,row,inside,u,hu,he⟩ := hh v hv
  have good : ok i := ⟨row,fun w hw=>by obtain ⟨q,hq,eq⟩:=inside w hw;rw [eq];exact hb q hq⟩
  refine ⟨i,by simpa [F,good] using hi,?_,u,hu,by simpa [F,good] using he⟩
  intro w hw
  obtain ⟨q,hq,eq⟩ := inside w hw
  exact ⟨q,hq,by simpa [F,good] using eq.symm⟩

/-- Final arbitrary-(p+1) assembly. Finitely many bad horizontal coordinates
are covered by constant horizontal clocks, their full transverse fibres
retained. All ordinary time intervals use affine clocks and the genuine
finite-row capture. No bound on the number of charts or the numerical jet
bound depends on the real input parameters. -/
theorem finish_section [Fintype I] [NeZero n] (un : Scalar b) (r : ℕ)
    {g : (I→ℝ)→Space (p+1)→Space n} (hg : ∀j,SliceGraph b (fun x u=>g x u j))
    {P : (I→ℝ)→ℝ→Prop} (hp : Test b P)
    (joint : Away (fun x t=>P x t→unit t→JointSmooth (ManyRow14.budget p r) (g x) t))
    (cs : ∀x t,unit t→P x t→FibreSmooth (ManyRow14.budget p r) (g x) t)
    (bd : ∀x t,unit t→P x t→FibreBound (2*r) B (g x) t) :
    ExactBank b (p+1) r (fun x=>∀z∈sectionImage (P x) (g x),inBox z) (fun x=>sectionImage (P x) (g x)) := by
  classical
  obtain ⟨L,H⟩ := time_cells un hp joint
  choose a d ha using H
  let D := cutBank g hg
  obtain ⟨M,hM,K,C,Q⟩ := prepared_refines un (bank_range D) r B
  let ok (x : I→ℝ) (i : Fin L) := GoodTime (P x) (JointSmooth (ManyRow14.budget p r) (g x)) (a x i) (d x i)
  let G (x : I→ℝ) (i : Fin L) := cutPlot (g x) (a x i) (d x i)
  let S (i : Fin L) (x : I→ℝ) := if ok x i then G x i '' {u|cube u} else ∅
  have inside (x : I→ℝ) (i : Fin L) (h:ok x i) (v : Space (p+1)) (hv:cube v) :
      G x i v ∈ sectionImage (P x) (g x) := by
    have hh := good_at h (hv 0)
    exact ⟨_,hh.1,hh.2,Fin.tail v,fun j=>hv j.succ,rfl⟩
  refine exact_join (S:=S) (fun i=>⟨M,hM,K,C,fun x hbox=>?_⟩) ?_ ?_
  · by_cases h:ok x i
    · have st := cut_state h (cs x) (bd x)
      have hv := Q _ (cut_member g hg x (a x i) (d x i)) st
      simpa only [S,ite_eq_left h] using refine_guard hv (fun u hu=>hbox _ (inside x i h u hu))
    simpa [S,h] using empty_guard M r K C
  · intro x _ i;by_cases h : ok x i
    · simp only [S,ite_eq_left h]
      rintro _ ⟨v,hv,rfl⟩;exact inside _ _ h v hv
    simp [S,h]
  intro x _ z
  rintro ⟨t,ht,hp,v,hv,rfl⟩
  obtain ⟨i,hi,s,hs,he⟩ := ha x t ht hp
  refine ⟨i,?_⟩
  have ok' : ok x i := hi
  rw [show S i x = G x i '' {u|cube u} by simp [S,ok']]
  refine ⟨Local.put s v,ManyRow14.put_cube hs hv,?_⟩
  change cutPlot _ _ _ (Local.put s v)=_
  rw [cutPlot_put,he]
end EAC.ResultI.Count.HP.Uniform.AffineCuts14
