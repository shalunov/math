module
public import ManySignCompile14
public import QuantifierFree14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Tape14
open EAC.ResultI.Count.HP.Uniform
variable {β α : Type} {U : Set (α→ℂ)}
def tag {β} : Instr β→Bool | .unary e _=>e | _=>true
def arg {β} : Instr β→(β→ℝ)→ℝ | .unary _ i,w=>w i | _,_=>0
def check {β} : Instr β→(β→ℝ)→ℝ→ℝ→ℝ→Prop
  | .unary _ i,w,a,b,c=>a=w i ∧ b=c
  | s,w,_,b,_=>b=s.eval w
theorem instr_iff (s:Instr β) (w:β→ℝ) (a b:ℝ) (h:check s w a b (value (tag s) a)) : b=s.eval w := by
  cases s with
  | unary e i=>obtain ⟨rfl,eq⟩:=h;exact eq
  | num _|ring _ _ _|inv _|flag _ _=>exact h
theorem checked (s:Instr β) (w:β→ℝ) :
    check s w (arg s w) (s.eval w) (value (tag s) (arg s w)) := by
  cases s with
  | unary _ _=>exact ⟨rfl,rfl⟩
  | num _|ring _ _ _|inv _|flag _ _=>rfl
@[reducible] def length : {β:Type}→Program β→ℕ
  | _,.read _=>0 | _,.step _ p=>length p+1
def tags : {β:Type}→(p:Program β)→Fin (length p)→Bool
  | _,.read _=>Fin.elim0
  | _,.step s p=>Fin.cons (tag s) (tags p)
def valid : {β:Type}→(p:Program β)→(β→ℝ)→Space (length p)→Space (length p)→Space (length p)→Prop
  | _,.read i,w,_,_,_=>w i=0
  | _,.step s p,w,a,b,c=>check s w (a 0) (b 0) (c 0) ∧
    valid p (Option.elim' (b 0) w) (Fin.tail a) (Fin.tail b) (Fin.tail c)
def leaves (p:Program β) (a:Space (length p)) : Space (length p) := fun i=>value (tags p i) (a i)
theorem leaves_zero (s:Instr β) (p:Program (Option β)) (a:Space (length p+1)) :
    leaves (.step s p) a 0=value (tag s) (a 0) := rfl
theorem leaves_tail (s:Instr β) (p:Program (Option β)) (a:Space (length p+1)) :
    Fin.tail (leaves (.step s p) a)=leaves p (Fin.tail a) := by funext i;rfl
theorem exact_run (p:Program β) (w:β→ℝ) :
    p.run w=0 ↔ ∃a b,valid p w a b (leaves p a) := by
  induction p with
  | read j=>exact ⟨fun h=>⟨0,0,h⟩,fun ⟨_,_,h⟩=>h⟩
  | step s p ih=>
    change p.run (Option.elim' (s.eval w) w)=0 ↔ _
    rw [ih];constructor
    · rintro ⟨a,b,h⟩
      refine ⟨Fin.cons (arg s w) a,Fin.cons (s.eval w) b,?_,?_⟩
      · exact checked s w
      simpa only [leaves_tail,Fin.tail_cons,Fin.cons_zero] using h
    rintro ⟨a,b,hs,h⟩;have e:=instr_iff s w (a 0) (b 0) hs
    refine ⟨Fin.tail a,Fin.tail b,?_⟩
    simpa only [leaves_tail,e] using h
theorem check_form (s:Instr β) {w:α→β→ℝ} {a b c':α→ℝ}
    (hw:V false U w) (ha:T false U a) (hb:T false U b) (hc:T false U c') :
    Form false U (fun z=>check s (w z) (a z) (b z) (c' z)) := by
  cases s with
  | num t=>exact Uniform.eq hb (Uniform.c (t:ℝ))
  | unary e i=>exact (Uniform.eq ha (hw i)).conj (Uniform.eq hb hc)
  | ring o i j=>
    cases o with
    | add=>exact Uniform.eq hb (by simpa only [Instr.eval,RingOp.apply,T,Complex.ofReal_add] using (hw i).add (hw j))
    | mul=>exact Uniform.eq hb (by simpa only [Instr.eval,RingOp.apply,T,Complex.ofReal_mul] using (hw i).mul (hw j))
    | sub=>exact Uniform.eq hb (Uniform.sub (hw i) (hw j))
  | inv i=>exact Uniform.eq hb (by simpa only [Instr.eval,one_div] using Uniform.div (Uniform.c 1) (hw i))
  | flag i j=>
    apply (Uniform.either ((Uniform.lt (hw i) (hw j)).conj (Uniform.eq hb (Uniform.c 1))) ((Uniform.lt (hw i) (hw j)).neg.conj (Uniform.eq hb (Uniform.c 0)))).congr
    intro z;change (_ ∧ _ ∨ _ ∧ _) ↔ _=if _ then _ else _;split_ifs <;> simp_all
theorem valid_form (p:Program β) {w:α→β→ℝ} {a b c':α→Space (length p)}
    (hw:V false U w) (ha:V false U a) (hb:V false U b) (hc:V false U c') :
    Form false U (fun z=>valid p (w z) (a z) (b z) (c' z)) := by
  induction p with
  | read i=>exact Uniform.eq (hw i) (Uniform.c 0)
  | step s p ih=>
    apply (check_form s hw (ha 0) (hb 0) (hc 0)).conj
    apply ih (w:=fun z=>Option.elim' (b z 0) (w z)) (a:=fun z=>Fin.tail (a z)) (b:=fun z=>Fin.tail (b z)) (c':=fun z=>Fin.tail (c' z))
    · intro i;cases i with | none=>exact hb 0 | some j=>exact hw j
    · exact fun i=>ha i.succ
    · exact fun i=>hb i.succ
    · exact fun i=>hc i.succ
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Tape14
