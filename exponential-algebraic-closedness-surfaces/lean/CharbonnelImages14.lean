module
public import CharbonnelClosure14
public import ManyExistential14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
open EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.Generic14
variable {I J S : Type} {n m k : ℕ}
def takeB (n:ℕ) : (m:ℕ)→Space (n+m)→Space m
  | 0, _=>Fin.elim0
  | m+1,z=>Fin.cons (z 0) (takeB n m (Fin.tail z))
def dropB (n:ℕ) : (m:ℕ)→Space (n+m)→Space n
  | 0,z=>z
  | m+1,z=>dropB n m (Fin.tail z)
theorem take_stack (x:Space n) (y:Space m) : takeB n m (Many14.stack m y x)=y := by
  induction m with
  | zero=>exact Subsingleton.elim .. 
  | succ m ih=>simp only [takeB,Many14.stack,Fin.cons_zero,Fin.tail_cons,ih];exact Fin.cons_self_tail y
theorem drop_stack (x:Space n) (y:Space m) : dropB n m (Many14.stack m y x)=x := by
  induction m with
  | zero=>rfl
  | succ m ih=>simp only [dropB,Many14.stack,Fin.tail_cons,ih]
theorem mem_cyl (B:S→Set (Space n)) (s:S) (m:ℕ) (z:Space (n+m)) :
    z∈cylinders B m s ↔ dropB n m z∈B s := by
  induction m with
  | zero=>rfl
  | succ m ih=>exact ih (Fin.tail z)
theorem take_coord (i:Fin m) : ∃j:Fin (n+m),∀z:Space (n+m),takeB n m z i=z j := by
  induction m with
  | zero=>exact i.elim0
  | succ m ih=>
    cases i using Fin.cases with
    | zero=>exact ⟨0,fun _=>rfl⟩
    | succ i=>obtain ⟨j,hj⟩:=ih i;exact ⟨j.succ,fun z=>hj (Fin.tail z)⟩
theorem drop_coord (m:ℕ) (i:Fin n) : ∃j:Fin (n+m),∀z:Space (n+m),dropB n m z i=z j := by
  induction m with
  | zero=>exact ⟨i,fun _=>rfl⟩
  | succ m ih=>obtain ⟨j,hj⟩:=ih;exact ⟨j.succ,fun z=>hj (Fin.tail z)⟩

def Semirel (R : (I→ℝ)→Space n→Space m→Prop) := ∀ {α:Type} {U:Set (α→ℂ)}
  {q:α→I→ℝ} {x:α→Space n} {y:α→Space m}, V false U q → V false U x → V false U y →
    Form false U (fun a=>R (q a) (x a) (y a))
def relImage (R:(I→ℝ)→Space n→Space m→Prop) (q:I→ℝ) (X:Set (Space n)) :=
  {y | ∃x∈X,R q x y}

/-- All semialgebraic correspondences, including discontinuous multivalued
ones and unbounded existential witnesses. The cap is independent of every
free old, relation, and future cut parameter. -/
theorem relImage_cuts [Fintype I] {B:S→Set (Space n)} (hb:CutPieces B)
    {R:(I→ℝ)→Space n→Space m→Prop} (hR:Semirel R) (p:S→I→ℝ) :
    CutPieces (fun s=>relImage R (p s) (B s)) := by
  intro J inst F hF
  let D (v:I⊕J→ℝ) := {w:Space (n+m)|
    R (v∘Sum.inl) (dropB n m w) (takeB n m w) ∧ takeB n m w ∈ F (v∘Sum.inr)}
  have hD:Format false D := by
    apply format_of;intro α U q w hq hw
    have td: V false U (fun a=>takeB n m (w a)):=by
      intro i;obtain ⟨j,hj⟩:=take_coord (n:=n) i
      simp only [hj];exact hw j
    have dd: V false U (fun a=>dropB n m (w a)):=by
      intro i;obtain ⟨j,hj⟩:=drop_coord m (n:=n) i
      simp only [hj];exact hw j
    exact (hR (fun j=>hq (.inl j)) dd td).conj (evalFormat hF (fun j=>hq (.inr j)) td)
  obtain ⟨K,H⟩:=cylinders_closed hb m hD
  refine ⟨K,fun s q=>?_⟩
  have con:Continuous (takeB n m):=continuous_pi (fun i=>by
    obtain ⟨j,hj⟩:=take_coord (n:=n) i;simp only [hj];exact continuous_apply j)
  have h:=pieces_image (H s (Sum.elim (p s) q)) con.continuousOn
  convert! h using 1
  ext y;constructor
  · rintro ⟨⟨x,hx,hr⟩,hf⟩
    let w:=Many14.stack m y x
    refine ⟨w,⟨(mem_cyl B s m w).mpr ?_,?_⟩,take_stack ..⟩
    · simpa [w,drop_stack] using hx
    change R _ (dropB n m w) (takeB n m w) ∧ takeB n m w ∈ F _
    simp only [w,drop_stack,take_stack];exact ⟨hr,hf⟩
  rintro ⟨w,⟨hb,hr,hf⟩,rfl⟩
  exact ⟨⟨_,(mem_cyl B s m w).mp hb,hr⟩,hf⟩

theorem bank_cuts [Fintype I] (e:Fin k→Bool) (j:Fin k→Fin n)
    {D:(I→ℝ)→Set (Space (n+k))} (hD:Format false D) (p:S→I→ℝ) :
    CutPieces (fun s=>{x|Many14.lift e j x∈D (p s)}) := by
  intro J inst F hF
  let A (v:I⊕J→ℝ):={w:Space (n+k)|w∈D (v∘Sum.inl) ∧ Many14.source w∈F (v∘Sum.inr)}
  have hA:Format false A:=by
    apply format_of;intro α U q w hq hw
    exact (evalFormat hD (fun i=>hq (.inl i)) hw).conj
      (evalFormat hF (fun i=>hq (.inr i)) (fun i=>hw (i.castAdd k)))
  obtain ⟨K,H⟩:=Compile.zeros_pieces_to_cuts (Many14.all_lengths k) e j hA
  refine ⟨K,fun s q=>?_⟩
  convert! H (Sum.elim (p s) q) using 1
  ext z;change (_ ∧ _) ↔ (_ ∧ Many14.source (Many14.lift e j z)∈F _);rw [Many14.source_lift];rfl
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
end
