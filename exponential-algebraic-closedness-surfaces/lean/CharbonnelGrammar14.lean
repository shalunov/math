module
public import CharbonnelImages14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
open EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.Generic14
variable {S I:Type} {n k d:ℕ}
inductive Description (S:Type) : {d:ℕ}→(S→Set (Space d))→Prop
  | bank {I:Type} [Fintype I] {k d:ℕ} {D:(I→ℝ)→Set (Space (d+k))} (h:Format false D)
    (e:Fin k→Bool) (j:Fin k→Fin d) (p:S→I→ℝ) : Description S (fun s=>{x|Many14.lift e j x∈D (p s)})
  | close {d:ℕ} {B:S→Set (Space d)} (h:Description S B) : Description S (fun s=>closure (B s))
  | rel {I:Type} [Fintype I] {n m:ℕ} {R:(I→ℝ)→Space n→Space m→Prop} (f:Semirel R)
    {B:S→Set (Space n)} (h:Description S B) (q:S→I→ℝ) : Description S (fun s=>relImage R (q s) (B s))
  | union {n:ℕ} {J:Type} [Fintype J] {D:J→S→Set (Space n)} (h:∀j,Description S (D j)) :
    Description S (fun s=>⋃j,D j s)

/-- All non-Boolean operations of Charbonnel's positive grammar (including
every rational affine slice and projection) may be applied repeatedly, in
arbitrary order, before any further independent semialgebraic family of cuts. -/
theorem Description.cuts {B:S→Set (Space n)} (h:Description S B):CutPieces B := by
  induction h with
  | bank f e j p=>exact bank_cuts e j f p
  | close _ ih=>exact closure_cuts ih
  | rel f _ q ih=>exact relImage_cuts ih f q
  | @union n J _ D _ ih=>
    intro I _ F hf
    choose K hK using fun j=>ih j hf
    refine ⟨_,fun s q=>pieces_join (fun j=>hK j s q) ?_⟩
    exact iUnion_inter (F q) (fun j=>D j s)
theorem Description.pieces {B:S→Set (Space n)} (h:Description S B) : ∃K,∀s,PieceCover K (B s) := by
  let U:=fun (_:Fin 0→ℝ)=> (univ:Set (Space n))
  have hz:Format false U:=format_of (fun _ _=>(Uniform.eq (Uniform.c 0) (Uniform.c 0)).congr (fun _=>by simp [U]))
  obtain ⟨K,H⟩:=h.cuts hz
  exact ⟨K,fun s=>by simpa [U] using H s 0⟩
theorem Description.boundaries {B:S→Set (Space 1)} (h:Description S B) :
    BoundaryFinite (fun z:S×ℝ=> (fun _ : Fin 1=>z.2)∈B z.1) := by
  obtain ⟨K,H⟩:=h.pieces
  refine ⟨2*K,fun s=>?_⟩
  let f:=fun x:Space 1=>x 0
  obtain ⟨C,hc,he⟩:=pieces_image (H s) (continuous_apply (0:Fin 1)).continuousOn
  obtain ⟨A,ha,hA⟩:=union_stable C hc
  have eq : (⋃i,C i)={t:ℝ|(fun _:Fin 1=>t)∈B s} := by
    rw [←he];ext t;constructor
    · rintro ⟨w,hw,rfl⟩
      have e:(fun _ : Fin 1=>w 0)=w:=by funext i;rw [Subsingleton.elim i 0]
      exact e.symm ▸ hw
    intro ht;exact ⟨_,ht,rfl⟩
  refine ⟨A,by simpa using ha,fun t hn=>?_⟩;have out:=hA t hn;rw [eq] at out;exact out
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
end
