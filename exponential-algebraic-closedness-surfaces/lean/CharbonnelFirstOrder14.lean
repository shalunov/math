module
public import CharbonnelGlobalCells14
public import CapsuleNormalize14
@[expose] public section
noncomputable section
open Set Filter Topology FirstOrder FirstOrder.Language
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Cell14
open Many14 Tape14
variable {β:Type} {d n k:ℕ}
abbrev ComplementClosed := ∀ {d:ℕ} {S:Set (Space d)},Positive S→Positive Sᶜ
abbrev PosOps := Ops (fun _ S=>Positive S)

theorem formula_qf_positive {φ:base.BoundedFormula β n} (hf:φ.IsQF)
    (ρ:β→Fin k⊕Fin d) (σ:Fin n→Fin k⊕Fin d) (q:Space k) :
    Positive {z:Space d|φ.Realize (env ρ q z) (env σ q z)} := by
  obtain ⟨C,ex⟩:=qf_capsule hf ρ σ
  exact ⟨k,C,ex.obtained q⟩

def raised {γ:Type} (r:γ→Fin k⊕Fin d) : γ→Fin k⊕Fin (d+1) := Sum.map id Fin.succ ∘ r
theorem read_raised {γ:Type} (r:γ→Fin k⊕Fin d) (q:Space k) (z:Space (d+1)) :
    env (raised r) q z=env r q (Fin.tail z) := by
  funext i;unfold env raised;cases e:r i <;>simp [Function.comp_apply,e,Fin.tail]

theorem formula_positive (H:PosOps) (cc:ComplementClosed) (φ:base.BoundedFormula β n)
    (ρ:β→Fin k⊕Fin d) (σ:Fin n→Fin k⊕Fin d) (q:Space k) :
    Positive {z:Space d|φ.Realize (env ρ q z) (env σ q z)} := by
  induction φ generalizing d with
  | falsum=>exact formula_qf_positive .falsum _ _ _
  | equal a b=>exact formula_qf_positive (.of_isAtomic (.equal a b)) _ _ _
  | rel f ts=>exact f.elim
  | imp φ ψ hφ hψ=>
    have pos:=cc (H.inter (hφ ρ σ) (cc (hψ ρ σ)))
    convert! pos using 1;ext z;change (_→_) ↔ ¬(_∧¬_);tauto
  | @all n φ ih=>
    let b:Fin (n+1)→Fin k⊕Fin (d+1):=Fin.snoc (raised σ) (Sum.inr (0:Fin (d+1)))
    let V:={w:Space (d+1)|φ.Realize (env (raised ρ) q w) (env b q w)}
    have pos:Positive V:=ih (raised ρ) b
    have out:=cc (H.image Fin.succ (cc pos))
    have eb (w:Space (d+1)):env b q w=Fin.snoc (env σ q (Fin.tail w)) (w 0) := by
      funext i;cases i using Fin.lastCases with
      | last=>simp only [env,b,Function.comp_apply,Fin.snoc_last,Sum.elim_inr]
      | cast i=>
        simpa only [env,b,Function.comp_apply,Fin.snoc_castSucc] using congrFun (read_raised σ q w) i
    convert! out using 1;ext z
    change (∀t:ℝ,φ.Realize (env ρ q z) (Fin.snoc (env σ q z) t)) ↔
        ¬∃w:Space (d+1),¬φ.Realize (env (raised ρ) q w) (env b q w) ∧ (w∘Fin.succ)=z
    simp_rw [read_raised,eb];constructor
    · rintro all ⟨w,bad,e⟩;apply bad;change Fin.tail w=z at e;rw [e];exact all (w 0)
    intro neg t;by_contra! no
    exact neg ⟨Local.put t z,no,rfl⟩

/-- Uses the finite support of the actual real constants of the formula,
not a claim of uniform bounds across formula syntax of arbitrary size. -/
theorem definable_positive (H:PosOps) (cc:ComplementClosed) {S:Set (Space d)}
    (h:(univ:Set ℝ).Definable base S) : Positive S := by
  classical
  obtain ⟨T,_,finite⟩:=Set.definable_iff_finitely_definable.mp h
  obtain ⟨φ,eS⟩:=Set.definable_iff_exists_formula_sum.mp finite
  let e:=Fintype.equivFin (↥(T:Set ℝ))
  let ρ:(↥(T:Set ℝ))⊕Fin d→Fin (Fintype.card (↥(T:Set ℝ)))⊕Fin d := Sum.map e id
  let q:Space (Fintype.card (↥(T:Set ℝ))):=fun i=>(e.symm i).1
  have pos:=formula_positive H cc φ ρ Fin.elim0 q
  rw [eS];convert! pos using 1
  ext z;simp only [mem_ofPred_eq,Formula.boundedFormula_realize_eq_realize];change φ.Realize (Sum.elim Subtype.val z) ↔ φ.Realize (env ρ q z)
  have eq:env ρ q z=Sum.elim Subtype.val z:=by
    funext i;cases i with
    | inl x=>simp [env,ρ,q]
    | inr j=>rfl
  rw [eq]

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Cell14
end
