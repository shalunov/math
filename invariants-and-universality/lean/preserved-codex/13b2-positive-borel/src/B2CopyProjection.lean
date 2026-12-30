import B2WidthRange
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}

theorem stagePattern.word (t : stagePattern V I J L π T R X W d)
    (p : copyGameRun V I J L π Q P G) (o : V.Map π (V.app L V.empty) Q)
    (l : levelTree V γ T) (k : V.mem i V.omega) (u : V.mem (V.app P i) X) :
    wordAt V γ T (V.app d (V.app P i)) (copyValue V P G W i) := by
  have a := (p.path.2 _ k).1
  obtain ⟨v,r,b⟩ := t.level _ a u
  have z := copied_member (p.atomic _ k) (t.localLabel _ a) r.1 b
  rw [p.read o k r] at z
  have w := (t.widths.2 _ a).1
  exact ⟨w,z,l.1 _ w _ z⟩

theorem stagePattern.chain (t : stagePattern V I J L π T R X W d)
    (p : copyGameRun V I J L π Q P G) (o : V.Map π (V.app L V.empty) Q)
    (r : nodeEdges V Z R) (jω : V.mem j V.omega) (ij : V.mem i j) (u : V.mem (V.app P i) X) :
    V.sub (copyValue V P G W i) (copyValue V P G W j) ∨
    V.sub (copyValue V P G W j) (copyValue V P G W i) := by
  have a := (p.path.2 _ (V.omega_ord.1 _ jω _ ij)).1
  have b := (p.path.2 _ jω).1
  obtain ⟨f,y,z,h,ff,fy,yl,zl,hr,yz,wz,zh⟩ := t.advance _ _ a b (p.legal _ _ jω ij) u
  unfold copyValue
  rw [p.commute _ _ jω ij _ _ _ ff fy (t.localLabel _ a) yl]
  exact r.of_copy (p.atomic _ jω) yl (t.localLabel _ b) zl hr.1 yz wz zh (p.read o jω hr)

theorem stagePattern.projection (t : stagePattern V I J L π T R X W d)
    (p : copyGameRun V I J L π Q P G) (o : V.Map π (V.app L V.empty) Q)
    (r : nodeEdges V Z R) (l : levelTree V γ T) : treePass V γ T := by
  obtain ⟨_,m⟩ := t.labels
  obtain ⟨Y,s⟩ := p.values m t.localLabel X
  refine l.projection (Y := Y) ?_ ?_ ?_
  · intro w h
    obtain ⟨i,k,u,rfl⟩ := (s _).mp h
    exact ⟨_,t.word p o l k u⟩
  · intro a b v w
    obtain ⟨i,k,u,rfl⟩ := (s _).mp v
    obtain ⟨j,n,c,rfl⟩ := (s _).mp w
    rcases V.omega_ord.2.2 _ _ k n with e|e|e
    · subst j
      exact .inl (fun _ h => h)
    · exact t.chain p o r n e u
    exact (t.chain p o r k e c).symm
  intro n h
  obtain ⟨i,k,u,e⟩ := t.widths_cofinal p _ h
  exact ⟨_,_,(s _).mpr ⟨i,k,u,rfl⟩,t.word p o l k u,e⟩

theorem copyGameDiagram.projection (q : copyGameDiagram V I E J L π Q ℛ μ)
    (b : copyGameBranch V ℛ μ σ) (t : stagePattern V I J L π T R X W d)
    (r : nodeEdges V Z R) (l : levelTree V γ T) : treePass V γ T := by
  obtain ⟨_,_,p⟩ := q.run b
  exact t.projection p q.original r l


end IU13B2.Dyadic.InternalTree.Loom
