module
public import StrictValuedWalls16
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14
variable {n m q:ℕ}
def rowScore (V:HExp q (n+1) m) (i:Fin m):Fin n→ℚ:=tailWeight (exponentRow V i)
theorem score_le_iff (V:HExp q (n+1) m) (a:Fin m→ℚ) (i j:Fin m) (w:Space n):
    (a i:ℝ)+costDir V w i≤(a j:ℝ)+costDir V w j ↔
      qaxis (rowScore V i-rowScore V j) w≤((a j-a i:ℚ):ℝ):=by
  have dif:qaxis (rowScore V i-rowScore V j) w=costDir V w i-costDir V w j:=by
    simp [costDir,rowScore,qaxis,sub_mul,Finset.sum_sub_distrib]
  rw [dif,Rat.cast_sub];constructor <;> intro h <;> linarith
def weakScoreCell (V:HExp q (n+1) m) (c:Vec m) (a:Fin m→ℚ) (I:Finset (Fin m)):Set (Space n):=
    {w|∀i∈I,∀j,c j≠0→qaxis (rowScore V i-rowScore V j) w≤((a j-a i:ℚ):ℝ)}
theorem weak_closed (V:HExp q (n+1) m) (c:Vec m) (a:Fin m→ℚ) (I:Finset (Fin m)):
    IsClosed (weakScoreCell V c a I):=by
  have e:weakScoreCell V c a I=⋂i∈I,⋂j,⋂ (_:c j≠0),{w|qrow (rowScore V i-rowScore V j) w≤((a j-a i:ℚ):ℝ)}:=by
    ext; simp [weakScoreCell]
  rw [e];repeat' (apply isClosed_iInter;intro)
  exact isClosed_le (qrow _).continuous continuous_const

/-- The nontrivially valued torus support of a complete Chow bank, from its
actual coefficient vector, is a finite union of closed rational polyhedra.
No balancing, pure dimension, or multiplicity assumptions enter. -/
theorem valued_polyhedra (V:HExp q (n+1) m) (inj:Function.Injective V) (c:Vec m) (a:Fin m→ℚ)
    (nc:c≠0) (good:∀w:Space n,let h:=inCoeff c (fun i=>(a i:ℝ)+costDir V w i); h≠0∧incidenceComplete V h):
    ∃K:Finset (Finset (Fin m)),valuedSupport V c (fun i=>(a i:ℝ))=⋃I∈K,weakScoreCell V c a I:=by
  classical
  let score(w:Space n)(i:Fin m):ℝ:=a i+costDir V w i
  let win(w:Space n):Finset (Fin m):=Finset.univ.filter (low c (score w))
  let S:=valuedSupport V c (fun i=>(a i:ℝ))
  let K:Finset (Finset (Fin m)):=Finset.univ.filter (fun I=>∃v∈S,win v=I)
  refine ⟨K,?_⟩
  ext w;constructor
  · intro hw
    refine mem_iUnion₂.mpr ⟨win w,by simp [K];exact ⟨_,hw,rfl⟩,?_⟩
    intro i hi j hj
    exact (score_le_iff ..).mp ((Finset.mem_filter.mp hi).2.2 j hj)
  · intro h
    obtain ⟨I,mem,weak⟩:=mem_iUnion₂.mp h
    obtain ⟨v,hv,eq⟩:=(Finset.mem_filter.mp mem).2
    apply valued_face_closed V inj c _ nc w v hv _ (good w)
    intro i li
    have iw:i∈I:=eq ▸ (show i∈win v by simpa [win,score] using li)
    exact ⟨li.1,fun j hij=>(score_le_iff ..).mpr (weak i iw j hij)⟩
theorem FrozenBank.valued_polyhedra {k d:ℕ} {B:Set (Vec k)} {τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ} {L:ℝ→Vec (n+1)} {p x}
    (C:FrozenBank B n τ x p L) (inj:Function.Injective C.data.w) (Y:Set (Vec (k+n)))
    (valid:∀ω:CoordRing B→ₐ[ℂ]ℂ,ω C.h≠0→C.data.valid Y ω) (lim:Tendsto p atTop (𝓝 x))
    (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹):
    ∃K:Finset (Finset (Fin C.data.m)),valuedSupport C.data.w C.residue (fun i=>(C.order i:ℝ))=
      ⋃I∈K,weakScoreCell C.data.w C.residue (fun i=>(C.order i:ℚ)) I:=by
  have gd(w:Space n):=C.all_initials inj Y valid lim time w
  have nc:C.residue≠0:=by
    intro eq;apply (gd 0).1;funext i;simp [inCoeff,low,eq]
  simpa using Phase15.valued_polyhedra C.data.w inj C.residue (fun i=>(C.order i:ℚ)) nc (by simpa using gd)
end EAC.ResultI.Phase15
end
