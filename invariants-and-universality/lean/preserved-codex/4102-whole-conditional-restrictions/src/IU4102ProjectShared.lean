import IU4102ProjectCarry
import IU4102ProjectMatch

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable {s : Setting M} {i f p q : M.obj} {R T B : N M → N M → Prop}
variable {mult mult₀ mult₁ local₀ local₁ : Prop}

variable {U T' g : M.obj}

theorem ProjectMatch.enumerate (a : ProjectMatch s i B local₀ local₁) :
    ∃ f g, IU4103.maps f M.omega M.omega ∧ IU4101.inj f ∧
      IU4103.maps g M.omega M.omega ∧ IU4101.inj g ∧
      (∀ m n, IU4102.val f m n → Siblings M.omega s.P.a s.L s.W i m n) ∧
      (∀ m : N M, (∃ z, IU4102.val f z m.v) ↔ ∃ n, B m n) ∧
      (∀ n : N M, (∃ z, IU4102.val g z n.v) ↔ ∃ m, B m n) ∧
      ∀ m n : N M, SharedIndex f g m.v n.v ↔ B m n := by
  have defB : D (base M) (fun x => ∃ n, B (asN M x) n) := by
    apply D.exN
    exact a.code (Num.norm (V.root M)).up (Num.norm (V.last _))
  obtain ⟨S,readS⟩ := IU823FO.sep M.omega defB
  have mem (m : N M) : M.mem m.v S ↔ ∃ n, B m n := by
    rw [readS,asN_v,and_iff_right m.ok]
  obtain ⟨f,gf,fi,par,range⟩ := fibre_indices s i S (fun _ h => ((readS _).mp h).1) (by
    intro k b
    obtain ⟨m,bm,sib,ok⟩ := a.common k b
    exact ⟨m,bm,sib,(mem _).mpr ok⟩)
  have left (m : N M) := (range m.v).trans (mem m)
  let next := fun m => pick 0 (B m)
  have code {Γ : Type u} {A : Ctx M Γ} {m : Γ → N M} (dm : Num A m) :
      Num A (fun t => next (m t)) :=
    Num.pick (a.code dm.up (Num.norm (V.last A)))
  obtain ⟨g,gg,readg⟩ := graph_exact M.omega (P:=IU4102.el M.omega)
    (code (Num.norm ((V.const f).rd (V.root M)))).v (fun _ _ => N.ok _)
  have read (z : M.obj) (m n : N M) (zm : IU4102.val f z m.v) : IU4102.val g z n.v ↔ B m n := by
    rw [readg,read_old gf zm,asN_v,and_iff_right (show M.mem z M.omega from (IU4103.typed gf zm).1)]
    obtain ⟨r,mr⟩ := (left m).mp ⟨_,zm⟩
    have nr : next m = r := pick_spec mr (fun _ q => a.second q mr)
    rw [nr]
    exact ⟨fun eq => (show n = r from N.ext eq).symm ▸ mr,
      fun mn => congrArg N.v (a.second mn mr)⟩
  have shared (m n : N M) : SharedIndex f g m.v n.v ↔ B m n := by
    refine ⟨fun ⟨z,zm,zn⟩ => (read z m n zm).mp zn,?_⟩
    intro mn
    obtain ⟨z,zm⟩ := (left m).mpr ⟨_,mn⟩
    exact ⟨z,zm,(read _ _ _ zm).mpr mn⟩
  refine ⟨f,g,gf,fi,gg,?_,par,left,?_,shared⟩
  · intro x y n xn yn
    let t : N M := ⟨n,(IU4103.typed gg xn).2⟩
    obtain ⟨m,xm⟩ := IU4103.total gf (IU4103.typed gg xn).1
    obtain ⟨l,yl⟩ := IU4103.total gf (IU4103.typed gg yn).1
    let b : N M := ⟨m,(IU4103.typed gf xm).2⟩
    let c : N M := ⟨l,(IU4103.typed gf yl).2⟩
    have eq : m = l := congrArg N.v (a.first ((read x b t xm).mp xn) ((read y c t yl).mp yn))
    exact fi _ _ _ (eq ▸ xm) yl
  intro n
  constructor
  · rintro ⟨x,xn⟩
    obtain ⟨m,xm⟩ := IU4103.total gf (IU4103.typed gg xn).1
    exact ⟨⟨m,(IU4103.typed gf xm).2⟩,(read _ _ _ xm).mp xn⟩
  rintro ⟨m,mn⟩
  obtain ⟨x,_,xn⟩ := (shared m n).mpr mn
  exact ⟨_,xn⟩

theorem project_common (s : Setting M) (gf : IU4103.maps f M.omega M.omega) (fi : IU4101.inj f)
    (par : ∀ m n, IU4102.val f m n → Siblings M.omega s.P.a s.L s.W i m n)
    (k : M.obj) (kw : M.mem k M.omega) :
    IU4102.emb (IU4102.el M.omega) (fun l => InFibre M.omega s.P.a s.L s.W i k l ∧
      ∃ m, IU4102.val f m l) := by
  obtain ⟨j,gj,ji⟩ := s.trees.fibreEmb (i:=i) (D₀:=IU4102.el M.omega)
    (T₀:=InFibre M.omega s.P.a s.L s.W i k) s.P.H kw
    ⟨M.omega,fun _ => Iff.rfl⟩ (fun _ a => a) (fun _ _ _ p => ⟨p.1,p.2.1⟩)
  have jw : IU4103.maps j M.omega M.omega := IU4101.retype gj (fun _ _ h => (IU4103.typed gj h).2.1)
  obtain ⟨r,gr,rd⟩ := payloadCompose s.P.H jw gf
  refine ⟨r,IU4101.retype gr ?_,?_⟩
  · intro n l nl
    obtain ⟨m,nm,ml⟩ := (rd n l).mp nl
    exact ⟨⟨(IU4103.typed gf ml).2,(IU4103.typed gj nm).2.2.trans (par _ _ ml)⟩,_,ml⟩
  intro b c l bl cl
  obtain ⟨x,bx,xl⟩ := (rd _ _).mp bl
  obtain ⟨y,cy,yl⟩ := (rd _ _).mp cl
  cases fi _ _ _ xl yl
  exact ji _ _ _ bx cy

/-- The input index and the target class number can be moved by
different actions. Only the resulting labels must preserve parent fibres. -/
theorem carry_projected (s : Setting M) (ia : M.mem i s.P.a)
    (u : TreeAction M.omega s.P.a s.L s.W U) (v : TreeAction M.omega s.P.a s.L s.W T')
    (gf : IU4103.maps f M.omega M.omega) (fi : IU4101.inj f)
    (P : N M → Prop) (defP : D (base M) (fun x => P (asN M x)))
    (range : ∀ m : N M, (∃ z, IU4102.val f z m.v) ↔ P m)
    (all : ¬ local₀ → ∀ m, P m)
    (other : local₀ → ∀ k b : N M, ∃ m : N M,
      b ≤ m ∧ Siblings M.omega s.P.a s.L s.W i k.v m.v ∧ ¬ P m)
    (parent : ∀ m n b c, IU4102.val f m n → IU4102.rel U i m b → IU4102.rel T' i n c →
      Siblings M.omega s.P.a s.L s.W i b c) :
    ∃ q, SharedLabels M.omega s.P.a s.L s.W i q local₀ ∧ Carried i U T' f q := by
  obtain ⟨q,gq,move⟩ := carry_map s ia u v gf
  have qi := carry_injective s ia u v gq move fi
  have par (b c : M.obj) (bc : IU4102.val q b c) : Siblings M.omega s.P.a s.L s.W i b c := by
    obtain ⟨m,mb⟩ := u.ontoAt ia (IU4103.typed gq bc).1
    obtain ⟨n,nc⟩ := v.ontoAt ia (IU4103.typed gq bc).2
    exact parent _ _ _ _ ((move _ _ _ _ mb nc).mp bc) mb nc
  have inc (n c : M.obj) (nc : IU4102.rel T' i n c) :
      (∃ b, IU4102.val q b c) ↔ P (asN M n) := by
    let l : N M := ⟨n,(v.types nc).2.1⟩
    rw [show asN M n = l from asN_v l,← range]
    constructor
    · rintro ⟨b,bc⟩
      obtain ⟨m,mb⟩ := u.ontoAt ia (IU4103.typed gq bc).1
      exact ⟨_,(move _ _ _ _ mb nc).mp bc⟩
    rintro ⟨m,mn⟩
    obtain ⟨b,mb⟩ := u.defined ia (IU4103.typed gf mn).1
    exact ⟨b,(move _ _ _ _ mb nc).mpr mn⟩
  refine ⟨q,⟨gq,qi,par,project_common s gq qi par,?_,?_⟩,move⟩
  · intro no c cw
    obtain ⟨n,nc⟩ := v.ontoAt ia cw
    exact (inc _ _ nc).mpr (all no _)
  intro yes c cw
  obtain ⟨n,nc⟩ := v.ontoAt ia cw
  exact carry_embedding s v nc (fun _ _ xy => (not_congr (inc _ _ xy)).mpr)
    (fibre_embedding s i n (fun m => ¬ P m) defP.neg (other yes ⟨n,(v.types nc).2.1⟩))

#print axioms ProjectMatch.enumerate
#print axioms project_common
#print axioms carry_projected

end IU4102PreparedSplit
