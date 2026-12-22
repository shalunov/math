module
public import ManyProgramTape14
public import PfaffAllLengths14
@[expose] public section
noncomputable section
open Set Filter Topology FirstOrder FirstOrder.Language
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Tape14
open Many14 EAC.ResultI.Count.HP.Uniform
variable {β I S : Type} {n d k m : ℕ}
def orig (d k:ℕ) (j:Fin d) := (j.castAdd k).castAdd k
def ins (d k:ℕ) (j:Fin k) := (j.natAdd d).castAdd k
def outs (d k:ℕ) (j:Fin k) := j.natAdd (d+k)
def env (ρ:β→I⊕Fin d) (q:I→ℝ) (z:Space d) : β→ℝ := Sum.elim q z ∘ ρ
def tapeSet (p:Program β) (ρ:β→I⊕Fin d) (q:I→ℝ) : Set (Space (((d+length p)+length p)+length p)) :=
  {v | valid p (env ρ q (source v ∘ orig d (length p))) (source v ∘ ins d (length p))
    (source v ∘ outs d (length p)) (target v)}
theorem tape_format (p:Program β) (ρ:β→I⊕Fin d) : Format false (tapeSet p ρ) := by
  let k:= length p;let N:=((d+k)+k)+k; let U:=joint (parameters I) (vars N)
  have hq:V false U Prod.fst:=fun i=>.var (.inl ⟨_,⟨i,rfl⟩,rfl⟩)
  have hz:V false U Prod.snd:=fun j=>.var (.inr ⟨_,⟨j,rfl⟩,rfl⟩)
  apply valid_form
  · intro i;change T false U (fun z=>Sum.elim z.1 (source z.2 ∘ orig d k) (ρ i))
    cases e:ρ i with
    | inl a=>exact hq a
    | inr j=>exact hz ((orig d k j).castAdd k)
  · exact fun i=>hz ((ins d k i).castAdd k)
  · exact fun i=>hz ((outs d k i).castAdd k)
  · exact fun i=>hz (i.natAdd ((d+k)+k))
theorem program_image (p:Program β) (ρ:β→I⊕Fin d) (q:I→ℝ) :
    (fun w:Space ((d+length p)+length p)=>w∘orig d (length p)) ''
      {w|lift (tags p) (ins d (length p)) w∈tapeSet p ρ q} = {z:Space d|p.run (env ρ q z)=0} := by
  let k:=length p
  ext z;constructor
  · rintro ⟨w,hw,rfl⟩
    change valid p _ _ _ _ at hw
    simp only [source_lift,target_lift] at hw
    exact (exact_run p _).mpr ⟨w∘ins d k,w∘outs d k,hw⟩
  intro hz;obtain ⟨a,b,hab⟩:=(exact_run p _).mp hz
  let w:=Fin.append (Fin.append z a) b
  have h₁:w∘orig d k=z:=by funext j;simp [w,orig,k]
  have h₂:w∘ins d k=a:=by funext j;simp [w,ins,k]
  have h₃:w∘outs d k=b:=by funext j;simp [w,outs,k]
  refine ⟨w,?_,h₁⟩
  change valid p _ _ _ _
  simp only [source_lift,target_lift]
  change valid p (env ρ q (w∘orig d k)) (w∘ins d k) (w∘outs d k) _
  rw [h₁,h₂,h₃]
  have h₄:(fun i=>value (tags p i) (w (ins d k i)))=leaves p a:=by
    funext i;exact congrArg (value (tags p i)) (congrFun h₂ i)
  change valid p (env ρ q z) a b (fun i=>value (tags p i) (w (ins d k i)))
  rwa [h₄]

theorem program_pieces [Fintype I] (p:Program β) (ρ:β→I⊕Fin d) (hc:EqualityCover (length p)) :
    ∃K,∀q,PieceCover K {z:Space d|p.run (env ρ q z)=0} := by
  let k:=length p
  obtain ⟨K,H⟩:=Compile.zeros_pieces_to_cuts hc (tags p) (ins d k) (tape_format p ρ)
  refine ⟨K,fun q=>?_⟩
  rw [←program_image p ρ q];exact pieces_image (H q) ((continuous_pi fun j=>continuous_apply (orig d k j)).continuousOn)

theorem program_of_qf {φ:base.BoundedFormula β n} (hf:φ.IsQF) :
    ∃p:Program (β⊕Fin n),∀u v,φ.Realize u v ↔ p.run (Sum.elim u v)=0 := by
  obtain ⟨f,wf,ff⟩:=Program.writes_qf hf
  obtain ⟨p,hp⟩:=wf id (.read none)
  refine ⟨p,fun u v=>?_⟩;rw [hp];change _ ↔ f _=0;rw [ff]
  simp only [Program.truth,ite_eq_left_iff,one_ne_zero,imp_false,not_not];rfl

theorem qf_pieces [Fintype I]  {φ:base.BoundedFormula β n} (hf:φ.IsQF)
    (ρ:β→I⊕Fin d) (σ:Fin n→I⊕Fin d) : ∃K,∀q,PieceCover K
      {z:Space d|φ.Realize (env ρ q z) (env σ q z)} := by
  obtain ⟨f,wf,ff⟩:=Program.writes_qf hf
  obtain ⟨p,hp⟩:=wf id (.read none)
  obtain ⟨K,H⟩:=program_pieces p (Sum.elim ρ σ) (all_lengths _)
  refine ⟨K,fun q=>?_⟩
  convert! H q using 1
  ext z;change _ ↔ p.run _=0
  rw [hp];change _ ↔ f _=0;rw [ff]
  simp only [Program.truth,ite_eq_left_iff,one_ne_zero,imp_false,not_not]
  rfl
theorem existential_image [Fintype I] {X:Type} [TopologicalSpace X] 
    {φ:base.BoundedFormula β n} (hf:φ.IsQF) (ρ:β→I⊕Fin d) (σ:Fin n→I⊕Fin d)
    (π:Space d→X) (hπ:Continuous π) : ∃K,∀q,
    PieceCover K {u:X|∃z,φ.Realize (env ρ q z) (env σ q z) ∧ π z=u} := by
  obtain ⟨K,H⟩:=qf_pieces hf ρ σ
  exact ⟨K,fun q=>pieces_image (H q) hπ.continuousOn⟩
theorem existential_boundary [Fintype I] 
    {φ:base.BoundedFormula β n} (hf:φ.IsQF) (ρ:β→I⊕Fin d) (σ:Fin n→I⊕Fin d)
    (π:Space d→ℝ) (hπ:Continuous π) :
    BoundaryFinite (fun z:(I→ℝ)×ℝ=>∃v,φ.Realize (env ρ z.1 v) (env σ z.1 v) ∧ π v=z.2) := by
  obtain ⟨K,H⟩:=existential_image hf ρ σ π hπ
  refine ⟨2*K,fun q=>?_⟩;obtain ⟨D,hd,he⟩:=H q
  obtain ⟨A,hA,ha⟩:=union_stable D hd
  refine ⟨A,by simpa using hA,fun t ht=>?_⟩
  have e:=ha t ht;rw [←he] at e;exact e
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Tape14
