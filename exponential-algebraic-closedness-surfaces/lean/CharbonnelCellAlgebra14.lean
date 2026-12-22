module
public import PfaffPositiveFrontier14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Cell14
variable {n p b:ℕ}
abbrev Family := (d:ℕ)→Set (Space d)→Prop
/- Only the elementary positive operations needed for our cell induction. -/
structure Ops (P:Family): Prop where
  full (d:ℕ) : P _ (univ:Set (Space d))
  inter {n:ℕ} {A B:Set (Space n)} : P _ A → P _ B → P _ (A∩B)
  join {n:ℕ} {J:Type} [Fintype J] (A:J→Set (Space n)) : (∀j,P _ (A j)) → P _ (⋃j,A j)
  image {n d:ℕ} (π:Fin d→Fin n) {A:Set (Space n)} : P _ A → P _ ((fun z:Space n=>z∘π) '' A)
  pre {n d:ℕ} (π:Fin d→Fin n) {A:Set (Space d)} : P _ A → P _ ((fun z:Space n=>z∘π) ⁻¹' A)

variable {P:Family} (H:Ops P)
def cyl (A:Set (Space n)) : Set (Space (n+1)) := Fin.tail ⁻¹' A
include H in
theorem pos_cyl {A:Set (Space n)} (h:P _ A) : P _ (cyl A) := H.pre Fin.succ h
theorem cont_tail : Continuous (Fin.tail : Space (n+1)→Space n) :=
  continuous_pi fun i=>continuous_apply i.succ
theorem cont_put {X:Type} [TopologicalSpace X] {f:X→ℝ} {g:X→Space n} {S:Set X}
    (hf:ContinuousOn f S) (hg:ContinuousOn g S) : ContinuousOn (fun x=>Local.put (f x) (g x)) S := by
  rw [continuousOn_pi];intro i;cases i using Fin.cases with
  | zero=>exact hf
  | succ i=>exact (continuous_apply i).continuousOn.comp hg (mapsTo_univ ..)

theorem preconnected_cyl {A:Set (Space n)} (h:IsPreconnected A) : IsPreconnected (cyl A) := by
  let ins:=fun p:ℝ×Space n=>Local.put p.1 p.2
  have co:Continuous ins := continuousOn_univ.mp (cont_put continuous_fst.continuousOn continuous_snd.continuousOn)
  have eq:cyl A=ins '' (univ×ˢA):=by
    ext z;constructor
    · intro hz;exact ⟨(z 0,Fin.tail z),⟨trivial,hz⟩,Uniform.ManyCapture14.put_tail z⟩
    rintro ⟨⟨t,x⟩,hx,rfl⟩;exact hx.2
  rw [eq];exact (isPreconnected_univ.prod h).image _ co.continuousOn

/-- Positive pieces with a continuously invertible coordinate projection.
The full-dimensional pieces are genuinely open, not merely sets with interior. -/
structure Chart (P:Family) (n:ℕ) where
  dim:ℕ
  le:dim≤n
  axis:Fin dim→Fin n
  dom:Set (Space dim)
  op:IsOpen dom
  con:IsPreconnected dom
  inv:Space dim→Space n
  cont:ContinuousOn inv dom
  left:∀x∈dom,inv x∘axis=x
  pos:P _ (inv '' dom)
  open_full:dim=n→IsOpen (inv '' dom)

def Chart.carrier (A:Chart P n):=A.inv '' A.dom
def Chart.push (A:Chart P n) (z:Space n):=z∘A.axis
theorem Chart.carrier_con (A:Chart P n):IsPreconnected A.carrier:=A.con.image _ A.cont
theorem Chart.members (A:Chart P n) {z:Space n} (hz:z∈A.carrier):A.push z∈A.dom ∧ A.inv (A.push z)=z := by
  rcases hz with ⟨u,hu,rfl⟩;change _∘_ ∈ _ ∧ _
  rw [A.left u hu];exact ⟨hu,by change A.inv (A.inv u∘A.axis)=_;rw [A.left u hu]⟩
include H in
theorem Chart.pos_dom (A:Chart P n):P _ A.dom := by
  have e:A.push '' A.carrier=A.dom:=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩;exact (A.members hw).1
    intro h;exact ⟨A.inv z,⟨z,h,rfl⟩,A.left z h⟩
  exact e ▸ H.image A.axis A.pos

def openChart (S:Set (Space n)) (p:P _ S) (o:IsOpen S) (c:IsPreconnected S):Chart P n where
  dim:=n
  le:=le_rfl
  axis:=id
  dom:=S
  op:=o
  con:=c
  inv:=id
  cont:=continuous_id.continuousOn
  left:=fun _ _=>rfl
  pos:=by simpa using p
  open_full:=fun _=>by simpa using o

def Match {J:Type} (W:Set (Space n)) (D:J→Set (Space n)):=∀j,W⊆D j ∨ Disjoint W (D j)
def Atlas {J:Type} (P:Family) (W:Set (Space n)) (D:J→Set (Space n)):Prop:=
  ∃ k:ℕ,∃a:Fin k→Chart P n,W=⋃i,(a i).carrier ∧ ∀i,Match (a i).carrier D

theorem Atlas.collect {J L:Type} [Fintype L] {W:Set (Space n)} {D:J→Set (Space n)} (B:L→Set (Space n))
    (cov:W=⋃l,B l) (h:∀l,Atlas P (B l) D):Atlas P W D := by
  classical
  choose k a eq hit using h
  let e:=Fintype.equivFin (Σl,Fin (k l))
  refine ⟨_,fun t=>a (e.symm t).1 (e.symm t).2,?_,fun t=>hit (e.symm t).1 (e.symm t).2⟩
  rw [cov];ext z;constructor
  · intro hz;obtain ⟨l,hl⟩:=mem_iUnion.mp hz;obtain ⟨i,hi⟩:=mem_iUnion.mp ((eq l) ▸ hl)
    exact mem_iUnion.mpr ⟨e ⟨l,i⟩,by dsimp only [];rw [e.symm_apply_apply];exact hi⟩
  intro hz;obtain ⟨i,hi⟩:=mem_iUnion.mp hz;exact mem_iUnion.mpr ⟨(e.symm i).1,by rw [eq];exact mem_iUnion.mpr ⟨(e.symm i).2,hi⟩⟩

def PartitionAt (P:Family) (d:ℕ) := ∀ (J:Type) [Fintype J] (D:J→Set (Space d)),
    (∀j,P _ (D j)) → Atlas P univ D

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Cell14
end
