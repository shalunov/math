import IU4102MatchStage

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101FiniteBasis IU4101SignedBasis IU4101SingleMatching
open IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101MatchingCertificate
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension IU4101ClosedShapeCode
open IU4101NumericBorel IU4101CoreRequestSequence IU4101SignedDemandRoster IU4101SortedDemandClosure IU4101Fusion IU4101Lock IU4102.Native Classical
noncomputable section
namespace IU4102Physical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
variable {s : Setting M} {B C T R S' V : M.obj} {p q : N M}

theorem targetRead (sh : Shape s w) (h : Meets w p q) : active s.P (lo q) := by
  have hr : lo p = lo q := sh.1.2.1 p q h
  exact hr ▸ sh.2.2 p q h

theorem onTargets (s : Setting M) (b : Batch M) (sh : Shape s w)
    (act : TreeAction M.omega s.P.a s.L s.W U) :
    ∃ v, Shape s v ∧ Holds s U v ∧ ∀ q, TargetUsed w q → TargetUsed v q := by
  let F : Fn M := fun i => hi (look w i)
  have code : MapCode F := fun dj => ((Num.const w).look dj).hi
  let good (l : N M) := l ≤ lo w → ∃ v, Shape s v ∧ Holds s U v ∧ Visited F v l
  have inside : D (base M) (fun γ => good (asN M γ)) := by
    let l := Num.norm (V.root M)
    apply D.imp (l.le (Num.const (lo w)))
    apply D.exN
    let u := Num.norm (V.last (base M))
    exact (closed_shape_code s.P s.L s.W u).and
      ((completes_code (V.const _) (V.const _) (V.const U) u).and (visited_code code u l.up))
  have start : good 0 := by
    refine fun _ => ⟨_,initial_closed (contextOf s b),?_,fun j hj => (lt0 j hj).elim⟩
    rintro _ _ ⟨i,ih,_⟩
    simp only [initial,IU4101Fusion.frame,lo_cp,lo_tab] at ih
    exact (lt0 i ih).elim
  have step (l : N M) (old : good l) : good (S l) := by
    intro le
    have l' := tll (next l) le
    obtain ⟨v,ok,com,prev⟩ := old (le_of_lt l')
    have ar := targetRead sh (p:=lo (look w l)) (q:=F l)
      ⟨l,l',(IU4101DenseMixed.pair_split _).symm⟩
    obtain ⟨t,p,_,sh',com',hit⟩ := cover_target s act ok com ar
    refine ⟨t,sh',com',?_⟩
    intro j jh
    rcases ltS.mp jh with rfl|jl
    · exact hit
    exact use_mono p (prev _ jl)
  obtain ⟨v,ok,com,all⟩ := D.ind (r:=good) inside start step (lo w) (IU823FO.refl _)
  refine ⟨v,ok,com,?_⟩
  rintro q ⟨p,i,iw,eq⟩
  have same : F i = q := by unfold F; rw [eq,hi_cp]
  exact same ▸ all _ iw

theorem shiftHolds (s : Setting M)
    (a : TreeAction M.omega s.P.a s.L s.W B)
    (old : TreeAction M.omega s.P.a s.L s.W R) (comp : ActionComposite B U R)
    (sh : Shape s w) (holds : Holds s U w)
    (sv : Shape s v) (h : Holds s R v) (cover : ∀ q, TargetUsed w q → TargetUsed v q)
    (new' : ActionComposite B T S') (done : Holds s S' v) : Holds s T w := by
  intro p q hit i ia pin
  have same : lo p = lo q := sh.1.2.1 _ _ hit
  have mv := holds _ _ hit i ia pin
  obtain ⟨r,rq⟩ := cover q ⟨p,hit⟩
  have eq : lo r = lo p := (show lo r = lo q from sv.1.2.1 _ _ rq).trans same.symm
  rw [← eq] at pin
  have prev := h _ _ rq i ia pin
  have next' := done _ _ rq i ia pin
  obtain ⟨m,rm⟩ := a.ontoAt ia (hi p).ok
  obtain ⟨b,rb,bq⟩ := (new' _ _ _).mp next'
  have e := old.distinct prev ((comp _ _ _).mpr ⟨_,rm,mv⟩)
  subst m
  exact a.single rb rm ▸ bq

theorem compositeRow (s : Setting M) {c : N M}
    (a : Move s B D₀ D₁) (act : TreeAction M.omega s.P.a s.L s.W U)
    (old : TreeAction M.omega s.P.a s.L s.W R) (comp : ActionComposite B U R)
    (com : Holds s R v) (row : IU4102.row s.R c.v Y)
    (st : Stage s.P s.L s.W D₀ Y (window s.P c) v) (seen : Seen s Y c v) :
    ∃ Y', Move s U D₁ Y' ∧ IU4102.row s.R c.v Y' := by
  obtain ⟨Y',hy,read⟩ := act.diagram s.P.H s.trees a.target
  have next' : Move s U D₁ Y' := ⟨act,a.target,hy,(read _).mpr rfl⟩
  have whole := comp.moves s.P.H s.trees old a next'
  have hx := (s.P.raw _).mpr a.source
  exact ⟨Y',next',checked_sound s.basis s.trees old hx ((s.P.raw _).mpr hy) com whole.acts
    (certified s.trees s.basis row st hx seen)⟩

#print axioms onTargets
#print axioms shiftHolds
#print axioms compositeRow
end IU4102Physical
