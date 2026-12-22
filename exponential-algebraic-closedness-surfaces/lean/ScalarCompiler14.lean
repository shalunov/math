module
public import ScalarProgram14
@[expose] public section
noncomputable section
open Set Function Polynomial FirstOrder FirstOrder.Language
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
variable {α β γ : Type}

def Instr.rename (f:β→γ) : Instr β→Instr γ
  | .num a=>.num a | .ring o i j=>.ring o (f i) (f j)
  | .unary e i=>.unary e (f i) | .inv i=>.inv (f i) | .flag i j=>.flag (f i) (f j)
theorem Instr.rename_eval (s:Instr β) (f:β→γ) (v:γ→ℝ) : (s.rename f).eval v=s.eval (v∘f) := by cases s <;> rfl

namespace Program
def rename : {β γ:Type}→Program β→(β→γ)→Program γ
  | _,_,.read j,ρ=>.read (ρ j)
  | _,_,.step s p,ρ=>.step (s.rename ρ) (p.rename (Option.map ρ))

theorem rename_run (p:Program β) (ρ:β→γ) (v:γ→ℝ) : (p.rename ρ).run v=p.run (v∘ρ) := by
  induction p generalizing γ with
  | read _=>rfl
  | step s p ih=>
    dsimp only [rename,run];rw [ih,Instr.rename_eval]
    apply congrArg p.run;funext j;cases j <;> rfl

def Writes (f:(β→ℝ)→ℝ) := ∀{γ:Type} (ρ:β→γ) (k:Program (Option γ)),∃p:Program γ,
  ∀v,p.run v=k.run (Option.elim' (f (v∘ρ)) v)

theorem writes_var (j:β) : Writes (fun v=>v j) := by
  intro γ ρ k;refine ⟨k.rename (Option.elim' (ρ j) id),fun v=>?_⟩
  rw [rename_run];apply congrArg k.run;funext i;cases i <;> rfl

theorem writes_num (a:ℤ) : Writes (fun _ : β→ℝ=>a) := by
  intro γ ρ k;exact ⟨.step (.num a) k,fun _=>rfl⟩

theorem writes_un {f:(β→ℝ)→ℝ} (hf:Writes f) (s : ∀{γ:Type},γ→Instr γ)
    (op:ℝ→ℝ) (hs:∀{γ:Type} (j:γ) (v:γ→ℝ),(s j).eval v=op (v j)) :
    Writes (fun x=>op (f x)) := by
  intro γ ρ k
  obtain ⟨p,h⟩:=hf ρ (.step (s none) (k.rename (Option.map some)))
  refine ⟨p,fun v=>?_⟩
  rw [h,run,rename_run,hs];apply congrArg k.run;funext j;cases j <;> rfl

theorem writes_bin {f g:(β→ℝ)→ℝ} (hf:Writes f) (hg:Writes g) (s : ∀{γ:Type},γ→γ→Instr γ)
    (op:ℝ→ℝ→ℝ) (hs:∀{γ:Type} (i j:γ) (v:γ→ℝ),(s i j).eval v=op (v i) (v j)) :
    Writes (fun x=>op (f x) (g x)) := by
  intro γ ρ k
  obtain ⟨q,hq⟩:=hg (some∘ρ) (.step (s (some none) none) (k.rename (Option.map (some∘some))))
  obtain ⟨p,hp⟩:=hf ρ q
  refine ⟨p,fun v=>?_⟩
  rw [hp,hq,run,rename_run,hs];apply congrArg k.run;funext j;cases j <;> rfl

theorem writes_ring {f g:(β→ℝ)→ℝ} (hf:Writes f) (hg:Writes g) (o:RingOp) :
    Writes (fun x=>o.apply (f x) (g x)) := writes_bin hf hg (.ring o) o.apply (fun _ _ _=>rfl)

theorem writes_flag {f g:(β→ℝ)→ℝ} (hf:Writes f) (hg:Writes g) :
    Writes (fun x=>if f x<g x then 1 else 0) := writes_bin hf hg .flag (fun a b:ℝ=>if a<b then 1 else 0) (fun _ _ _=>rfl)

set_option backward.isDefEq.respectTransparency false in
theorem writes_term (a : base.Term β) : Writes (fun v=>a.realize v) := by
  induction a with
  | var i=>exact writes_var i
  | func s ts ih=>
    change Symbol _ at s
    cases s with
    | plus=>exact writes_ring (f:=fun v=>(ts 0).realize v) (g:=fun v=>(ts 1).realize v) (ih 0) (ih 1) .add
    | minus=>exact writes_ring (f:=fun v=>(ts 0).realize v) (g:=fun v=>(ts 1).realize v) (ih 0) (ih 1) .sub
    | times=>exact writes_ring (f:=fun v=>(ts 0).realize v) (g:=fun v=>(ts 1).realize v) (ih 0) (ih 1) .mul
    | ltFlag=>exact writes_flag (f:=fun v=>(ts 0).realize v) (g:=fun v=>(ts 1).realize v) (ih 0) (ih 1)
    | inv=>exact writes_un (f:=fun v=>(ts 0).realize v) (ih 0) .inv (fun z=>z⁻¹) (fun _ _=>rfl)
    | exp=>exact writes_un (f:=fun v=>(ts 0).realize v) (ih 0) (.unary true) Real.exp (fun _ _=>rfl)
    | atan=>exact writes_un (f:=fun v=>(ts 0).realize v) (ih 0) (.unary false) Real.arctan (fun _ _=>rfl)

theorem writes_uniform {S A : Type} [CommRing A] {f:(β→ℝ)→ℝ} (h:Writes f) (T:OpenTower S A) (v:β→A) :
    ThinOn T.dom (fun x t=>f (fun j=>T.ev x t (v j))=0) := by
  obtain ⟨p,hp⟩ := h id (.read none)
  apply thin_congr _ (p.uniform T v)
  intro x t _;change p.run _=0 ↔ _; rw [hp];rfl

end Program
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
