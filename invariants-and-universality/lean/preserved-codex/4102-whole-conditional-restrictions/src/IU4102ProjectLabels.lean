import IU4102ProjectClasses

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

theorem project_val (gf : IU4103.maps f M.omega M.omega) (m : N M) :
    IU4102.val f m.v (IU823FO.val M f m).v := by
  obtain ⟨n,mn⟩ := IU4103.total gf m.ok
  let t : N M := ⟨n,(IU4103.typed gf mn).2⟩
  unfold IU823FO.val
  rw [read_old gf mn,show asN M n = t from asN_v t]
  exact mn

theorem project_eq (gf : IU4103.maps f M.omega M.omega) {m n : N M}
    (mn : IU4102.val f m.v n.v) : IU823FO.val M f m = n :=
  N.ext (IU4103.unique gf (project_val gf m) mn)

def ClassFirst (R : N M → N M → Prop) (m : N M) := ∀ n, n < m → ¬ R m n

theorem ProjectClasses.first (g : ProjectClasses s i R mult) (m : N M) :
    ∃ n, R m n ∧ ClassFirst R n := by
  obtain ⟨n,mn,least⟩ := Machine.least
    (g.code (Num.const m) (Num.norm (V.root M))) ⟨m,g.refl m⟩
  exact ⟨n,mn,fun k kn nk => least k kn (g.trans mn nk)⟩

theorem ProjectClasses.first_eq (g : ProjectClasses s i R mult) {m n : N M}
    (fm : ClassFirst R m) (fn : ClassFirst R n) (mn : R m n) : m = n :=
  anti ((total m n).resolve_right fun h => fm n h mn)
    ((total n m).resolve_right fun h => fn m h (g.symm mn))

/-- Use the model's own least representatives, enumerated within each
parent fibre by the checked free-digit enumeration. -/
theorem ProjectClasses.representatives (g : ProjectClasses s i R mult) :
    ∃ f, IU4103.maps f M.omega M.omega ∧ IU4101.inj f ∧
      (∀ k l, IU4102.val f k l → Siblings M.omega s.P.a s.L s.W i k l) ∧
      ∀ l : N M, (∃ k, IU4102.val f k l.v) ↔ ClassFirst R l := by
  have dc : D (base M) (fun x => ClassFirst R (asN M x)) := by
    apply D.allN
    let n := Num.norm (V.last (base M))
    let m := (Num.norm (V.root M)).up
    exact (n.lt m).imp (g.code m n).neg
  obtain ⟨U,hu⟩ := IU823FO.sep M.omega dc
  have mem (l : N M) : M.mem l.v U ↔ ClassFirst R l := by
    rw [hu,and_iff_right l.ok,asN_v]
  have many (k b : N M) : ∃ l : N M, b ≤ l ∧
      Siblings M.omega s.P.a s.L s.W i k.v l.v ∧ M.mem l.v U := by
    obtain ⟨m,sib,fresh⟩ := g.fresh k b
    obtain ⟨l,ml,fl⟩ := g.first m
    exact ⟨l,(total b l).resolve_right fun lb => fresh l lb ml,
      sib.trans (g.parent ml),(mem l).mpr fl⟩
  obtain ⟨f,gf,fi,par,cv⟩ := fibre_indices s i U (fun _ lu => ((hu _).mp lu).1) many
  exact ⟨f,gf,fi,par,fun l => (cv _).trans (mem l)⟩

structure ProjectLabels (s : Setting M) (i : M.obj) (R : N M → N M → Prop)
    (mult : Prop) (p f : M.obj) : Prop where
  labels : ClassLabels M.omega s.P.a s.L s.W i p mult
  sectionMap : IU4103.maps f M.omega M.omega
  projects : ∀ m n : N M, IU4102.val p m.v n.v ↔ R m (IU823FO.val M f n)
  groups : ∀ m n : N M, InGroup p m.v n.v ↔ R m n

theorem ProjectClasses.selection (g : ProjectClasses s i R mult) :
    ∃ p f, ProjectLabels s i R mult p f := by
  obtain ⟨f,gf,fi,par,cv⟩ := g.representatives
  let repr := IU823FO.val M f
  let idx := fun m : N M => pick 0 (fun n => R m (repr n))
  have code {Γ : Type u} {A : Ctx M Γ} {m : Γ → N M} (dm : Num A m) :
      Num A (fun t => idx (m t)) :=
    Num.pick (g.code dm.up (Num.val (V.const f) (Num.norm (V.last A))))
  have first (n : N M) := (cv (repr n)).mp ⟨n.v,project_val gf n⟩
  have index (m n : N M) (h : R m (repr n)) : idx m = n := by
    apply pick_spec (p:=fun l => R m (repr l)) (y:=n) h
    intro l ml
    have eq := g.first_eq (first l) (first n) (g.trans (g.symm ml) h)
    exact N.ext (fi _ _ _ (congrArg N.v eq ▸ project_val gf l) (project_val gf n))
  have good (m : N M) : R m (repr (idx m)) := by
    obtain ⟨l,ml,fl⟩ := g.first m
    obtain ⟨n,nl⟩ := (cv l).mpr fl
    let t : N M := ⟨n,(IU4103.typed gf nl).1⟩
    have eq : repr t = l := project_eq gf nl
    rw [← eq] at ml
    rw [index m t ml]
    exact ml
  obtain ⟨p,gp,rd⟩ := graph_exact M.omega (P:=IU4102.el M.omega)
    (code (Num.norm (V.root M))).v (fun _ _ => N.ok _)
  have projects (m n : N M) : IU4102.val p m.v n.v ↔ R m (repr n) := by
    rw [rd,asN_v,and_iff_right m.ok]
    exact ⟨fun e => (show n = idx m from N.ext e).symm ▸ good m,
      fun h => congrArg N.v (index m n h).symm⟩
  have groups (m n : N M) : InGroup p m.v n.v ↔ R m n := by
    constructor
    · rintro ⟨l,ml,nl⟩
      let t : N M := ⟨l,(IU4103.typed gp ml).2⟩
      exact g.trans ((projects m t).mp ml) (g.symm ((projects n t).mp nl))
    intro mn
    exact ⟨_,(projects m (idx m)).mpr (good m),
      (projects n (idx m)).mpr (g.trans (g.symm mn) (good m))⟩
  refine ⟨p,f,⟨⟨gp,?_,?_,?_,?_⟩,gf,projects,groups⟩⟩
  · intro n nw
    let t : N M := ⟨n,nw⟩
    exact ⟨_,(projects (repr t) t).mpr (g.refl _)⟩
  · intro m n mn
    let a : N M := ⟨m,(IU4103.typed gp mn).1⟩
    let b : N M := ⟨n,(IU4103.typed gp mn).2⟩
    exact (g.parent ((projects a b).mp mn)).trans (par _ _ (project_val gf b)).symm
  · intro no m n l ml nl
    let a : N M := ⟨m,(IU4103.typed gp ml).1⟩
    let b : N M := ⟨n,(IU4103.typed gp nl).1⟩
    exact congrArg N.v (g.unique no ((groups a b).mp ⟨l,ml,nl⟩))
  intro yes k kw
  let a : N M := ⟨k,kw⟩
  obtain ⟨q,gq,qi,cover⟩ := indices (R (repr a))
    (g.code (Num.const _) (Num.norm (V.root M))) (g.many yes _)
  refine ⟨q,IU4101.retype gq ?_,qi⟩
  intro n l nl
  let b : N M := ⟨l,(IU4103.typed gq nl).2⟩
  exact (projects b a).mpr (g.symm ((cover b).mp ⟨n,nl⟩))

theorem ProjectClasses.labels (g : ProjectClasses s i R mult) :
    ∃ p, ClassLabels M.omega s.P.a s.L s.W i p mult ∧
      ∀ m n : N M, InGroup p m.v n.v ↔ R m n := by
  obtain ⟨p,_,h⟩ := g.selection
  exact ⟨p,h.labels,h.groups⟩

/-- At an absent rank no row values constrain the class projection. -/
theorem inactive_labels (s : Setting M) (ad : IU4102.AD M.omega) (i : M.obj)
    (mult localOnly : Prop) :
    ∃ p q, ClassLabels M.omega s.P.a s.L s.W i p mult ∧
      SharedLabels M.omega s.P.a s.L s.W i q localOnly := by
  obtain ⟨_,_,many⟩ := s.trees.richRosters s.P.H ad i
  obtain ⟨_,p,_,hp⟩ := many.index s.P.H mult
  obtain ⟨q,_,hq,_⟩ := many.index s.P.H localOnly
  exact ⟨p,q,hp,hq⟩

#print axioms ProjectClasses.representatives
#print axioms ProjectClasses.selection
#print axioms ProjectClasses.labels
#print axioms inactive_labels

end IU4102PreparedSplit
