import IU4102ProjectShared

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

variable {U V' : M.obj}

/-- Use a common action on the shared index. The image on each side
follows the permutation of class numbers for that side. -/
theorem ProjectMatch.labels (ia : M.mem i s.P.a)
    (u : TreeAction M.omega s.P.a s.L s.W U) (v : TreeAction M.omega s.P.a s.L s.W V')
    (parent : ∀ (m n : N M) (b c : M.obj), IU4102.rel U i m.v b → IU4102.rel V' i n.v c →
      B m n → Siblings M.omega s.P.a s.L s.W i b c)
    (a : ProjectMatch s i B local₀ local₁) :
    ∃ q q', SharedLabels M.omega s.P.a s.L s.W i q local₀ ∧
      SharedLabels M.omega s.P.a s.L s.W i q' local₁ ∧
      ∀ (m n : N M) (b c : M.obj), IU4102.rel U i m.v b → IU4102.rel V' i n.v c →
        (SharedIndex q q' b c ↔ B m n) := by
  obtain ⟨f,g,gf,fi,gg,gi,par,left,right,shared⟩ := a.enumerate
  have defL : D (base M) (fun x => ∃ n, B (asN M x) n) := by
    apply D.exN
    exact a.code (Num.norm (V.root M)).up (Num.norm (V.last _))
  have defR : D (base M) (fun x => ∃ m, B m (asN M x)) := by
    apply D.exN
    exact a.code (Num.norm (V.last _)) (Num.norm (V.root M)).up
  obtain ⟨q,l,r⟩ := carry_projected s ia u u gf fi (fun m => ∃ n, B m n) defL
    left a.all₀ a.other₀ (fun _ _ _ _ mn mb nc =>
      (u.siblingsIff s.P.H s.trees mb nc).mp (par _ _ mn))
  have other (z n t c : M.obj) (zn : IU4102.val g z n) (zt : IU4102.rel U i z t)
      (nc : IU4102.rel V' i n c) : Siblings M.omega s.P.a s.L s.W i t c := by
    obtain ⟨m,zm⟩ := IU4103.total gf (u.types zt).2.1
    obtain ⟨b,mb⟩ := u.defined ia (IU4103.typed gf zm).2
    let x : N M := ⟨m,(u.types mb).2.1⟩
    let y : N M := ⟨n,(v.types nc).2.1⟩
    exact ((u.siblingsIff s.P.H s.trees zt mb).mp (par _ _ zm)).trans
      (parent x y b c mb nc ((shared x y).mp ⟨z,zm,zn⟩))
  obtain ⟨q',l',r'⟩ := carry_projected s ia u v gg gi (fun n => ∃ m, B m n) defR
    right a.all₁ a.other₁ other
  refine ⟨q,q',l,l',?_⟩
  intro m n b c mb nc
  rw [← shared]
  constructor
  · rintro ⟨t,tb,tc⟩
    obtain ⟨z,zt⟩ := u.ontoAt ia (IU4103.typed l.labels tb).1
    exact ⟨z,(r _ _ _ _ zt mb).mp tb,(r' _ _ _ _ zt nc).mp tc⟩
  rintro ⟨z,zm,zn⟩
  obtain ⟨t,zt⟩ := u.defined ia (IU4103.typed gf zm).1
  exact ⟨t,(r _ _ _ _ zt mb).mpr zm,(r' _ _ _ _ zt nc).mpr zn⟩

/-- Number both sets of equivalence classes and realize their partial
bijection in the physical coordinates after the given actions. -/
theorem ProjectPair.labels (ia : M.mem i s.P.a)
    (u : TreeAction M.omega s.P.a s.L s.W U) (v : TreeAction M.omega s.P.a s.L s.W V')
    (parent : ∀ (m n : N M) (b c : M.obj), IU4102.rel U i m.v b → IU4102.rel V' i n.v c →
      B m n → Siblings M.omega s.P.a s.L s.W i b c)
    (data : ProjectPair s i R T B mult₀ mult₁ local₀ local₁) :
    ∃ p p' q q', ClassLabels M.omega s.P.a s.L s.W i p mult₀ ∧
      ClassLabels M.omega s.P.a s.L s.W i p' mult₁ ∧
      SharedLabels M.omega s.P.a s.L s.W i q local₀ ∧
      SharedLabels M.omega s.P.a s.L s.W i q' local₁ ∧
      (∀ (m n : N M) (b c : M.obj), IU4102.rel U i m.v b → IU4102.rel U i n.v c →
        (InGroup p b c ↔ R m n)) ∧
      (∀ (m n : N M) (b c : M.obj), IU4102.rel V' i m.v b → IU4102.rel V' i n.v c →
        (InGroup p' b c ↔ T m n)) ∧
      ∀ (m n : N M) (b c : M.obj), IU4102.rel U i m.v b → IU4102.rel V' i n.v c →
        (MemberPair p p' q q' b c ↔ B m n) := by
  obtain ⟨r,f,l⟩ := data.left.selection
  obtain ⟨r',g,h⟩ := data.right.selection
  obtain ⟨p,lp,move⟩ := carry_classes s ia u l.labels
  obtain ⟨p',lp',move'⟩ := carry_classes s ia v h.labels
  have par (m n : N M) (b c : M.obj) (mb : IU4102.rel U i m.v b) (nc : IU4102.rel V' i n.v c)
      (hit : Projected B f g m n) : Siblings M.omega s.P.a s.L s.W i b c := by
    let x := val M f m
    let y := val M g n
    obtain ⟨b',xb⟩ := u.defined ia x.ok
    obtain ⟨c',yc⟩ := v.defined ia y.ok
    have xm := (l.projects x m).mpr (data.left.refl _)
    have yn := (h.projects y n).mpr (data.right.refl _)
    have left := lp.parent _ _ ((move _ _ _ _ xb mb).mpr xm)
    have right := lp'.parent _ _ ((move' _ _ _ _ yc nc).mpr yn)
    exact left.symm.trans ((parent x y b' c' xb yc hit).trans right)
  obtain ⟨q,q',lq,lq',shared⟩ := (data.matching l h).labels ia u v par
  refine ⟨p,p',q,q',lp,lp',lq,lq',?_,?_,?_⟩
  · exact fun m n _ _ mb nc => (carry_group s ia u l.labels lp move mb nc).trans (l.groups m n)
  · exact fun m n _ _ mb nc => (carry_group s ia v h.labels lp' move' mb nc).trans (h.groups m n)
  intro m n b c mb nc
  let x := val M r m
  let y := val M r' n
  obtain ⟨b',xb⟩ := u.defined ia x.ok
  obtain ⟨c',yc⟩ := v.defined ia y.ok
  have mx := project_val l.labels.labels m
  have ny := project_val h.labels.labels n
  have bb := (move _ _ _ _ mb xb).mpr mx
  have cc := (move' _ _ _ _ nc yc).mpr ny
  have eq := (shared x y b' c' xb yc).trans
    (data.projected_iff l h (m:=m) (n:=n) (a:=x) (b:=y) mx ny)
  refine ⟨?_,fun mn => ⟨b',c',bb,cc,eq.mpr mn⟩⟩
  rintro ⟨d,e,bd,ce,de⟩
  cases IU4103.unique lp.labels bb bd
  cases IU4103.unique lp'.labels cc ce
  exact eq.mp de

#print axioms ProjectMatch.labels
#print axioms ProjectPair.labels

end IU4102PreparedSplit
