import IU4102WordShift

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
variable {s : Setting M} {R T B C A₀ A₁ U₀ U₁ Y₀ Y₁ : M.obj}

structure Start (s : Setting M) where
  layout : Layout s
  D₀ : M.obj
  D₁ : M.obj
  A₀ : M.obj
  A₁ : M.obj
  Y₀ : M.obj
  Y₁ : M.obj
  left : Move s A₀ D₀ Y₀
  right : Move s A₁ D₁ Y₁
  typed : layout.Typed Y₀ Y₁

variable (g : Start s) (F : Layout s)

abbrev Action (s : Setting M) (R : M.obj) := TreeAction M.omega s.P.a s.L s.W R

def Start.Paired (R T : M.obj) :=
  Action s R ∧ Action s T ∧ ∃ U₀ U₁, g.layout.Actions U₀ U₁ ∧
    ActionComposite g.A₀ U₀ R ∧ ActionComposite g.A₁ U₁ T

def Start.Done (w v : N M) :=
  ∃ R T, g.Paired R T ∧ Holds s R w ∧ Holds s T v

theorem actionCode (s : Setting M) {R : Γ → M.obj} (r : V A R) :
    D A (fun t => Action s (R t)) := by
  obtain ⟨X,h⟩ := bankSpace s.P.H M.omega s.P.a s.L s.W
  exact (r.mem (V.const X)).congr fun _ => h _

theorem Layout.actionsCode {R T : Γ → M.obj} (r : V A R) (t : V A T) :
    D A (fun x => F.Actions (R x) (T x)) := by
  obtain ⟨X,_,h⟩ := jointSpace s.P.H M.omega s.P.a s.L s.W F.k F.i F.j F.c₀ F.c₁
    F.p₀ F.p₁ F.q₀ F.q₁ F.e₀ F.e₁
  exact (val_code' (V.const X) r t).congr fun _ => h _ _

theorem compositeCode (B : M.obj) {R T : Γ → M.obj} (r : V A R) (t : V A T) :
    D A (fun x => ActionComposite B (R x) (T x)) := by
  apply D.all
  apply D.all
  apply D.all
  let i := (V.last A).up.up
  let m := (V.last A.up).up
  let n := V.last A.up.up
  apply D.iff (rel_code' t.up.up.up i m n)
  apply D.ex
  let b := V.last A.up.up.up
  exact (rel_code' (V.const B) i.up m.up b).and (rel_code' r.up.up.up.up i.up b n.up)

theorem Start.pairedCode {R T : Γ → M.obj} (r : V A R) (t : V A T) :
    D A (fun x => g.Paired (R x) (T x)) := by
  apply D.and (actionCode s r)
  apply D.and (actionCode s t)
  apply D.ex
  apply D.ex
  let u := (V.last A).up
  let v := V.last A.up
  exact (g.layout.actionsCode u v).and
    ((compositeCode g.A₀ u r.up.up).and (compositeCode g.A₁ v t.up.up))

theorem Start.doneCode {w v : Γ → N M} (dw : Num A w) (dv : Num A v) :
    D A (fun x => g.Done (w x) (v x)) := by
  apply D.ex
  apply D.ex
  let u := (V.last A).up
  let v := V.last A.up
  exact (g.pairedCode u v).and ((completes_code (V.const _) (V.const _) u dw.up.up).and
    (completes_code (V.const _) (V.const _) v dv.up.up))

theorem compositeAssoc {D E : M.obj} (x : ActionComposite A₀ B C)
    (y : ActionComposite B R D) (z : ActionComposite C R E) :
    ActionComposite A₀ D E := by
  intro i m n
  rw [z]
  constructor
  · rintro ⟨l,ml,ln⟩
    obtain ⟨b,mb,bl⟩ := (x _ _ _).mp ml
    exact ⟨b,mb,(y _ _ _).mpr ⟨l,bl,ln⟩⟩
  rintro ⟨b,mb,bn⟩
  obtain ⟨l,bl,ln⟩ := (y _ _ _).mp bn
  exact ⟨l,(x _ _ _).mpr ⟨b,mb,bl⟩,ln⟩

theorem Start.Paired.nextPair (pair : g.Paired R T) (next' : g.layout.Actions B C) :
    ∃ R' T', g.Paired R' T' ∧ ActionComposite R B R' ∧ ActionComposite T C T' := by
  obtain ⟨r,t,U,V,both,x,y⟩ := pair
  obtain ⟨U',V',acts,l,h⟩ := both.follow s.P.H next'
  obtain ⟨R',r',u⟩ := r.thenAction s.P.H next'.left
  obtain ⟨T',t',v⟩ := t.thenAction s.P.H next'.right
  exact ⟨R',T',⟨r',t',U',V',acts,compositeAssoc x l u,compositeAssoc y h v⟩,u,v⟩

theorem Start.Paired.typed (pair : g.Paired R T) (a : Move s R g.D₀ Y)
    (b : Move s T g.D₁ Z) : g.layout.Typed Y Z := by
  obtain ⟨r,t,U,V,both,x,y⟩ := pair
  obtain ⟨Y',hy,fy⟩ := both.left.diagram s.P.H s.trees g.left.target
  obtain ⟨Z',hz,fz⟩ := both.right.diagram s.P.H s.trees g.right.target
  have l : Move s U g.Y₀ Y' := ⟨both.left,g.left.target,hy,(fy _).mpr rfl⟩
  have h : Move s V g.Y₁ Z' := ⟨both.right,g.right.target,hz,(fz _).mpr rfl⟩
  obtain ⟨_,_,ey⟩ := r.diagram s.P.H s.trees g.left.source
  obtain ⟨_,_,ez⟩ := t.diagram s.P.H s.trees g.right.source
  have eq := ((ey Y).mp a.acts).trans ((ey Y').mp (x.moves s.P.H s.trees r g.left l).acts).symm
  have eq' := ((ez Z).mp b.acts).trans ((ez Z').mp (y.moves s.P.H s.trees t g.right h).acts).symm
  rw [eq,eq']
  exact both.transport s.P.H s.trees g.layout.ka g.layout.ki g.layout.ij g.layout.left g.layout.right l h g.typed

#print axioms Start.doneCode
#print axioms Start.Paired.nextPair
#print axioms Start.Paired.typed
end IU4102Physical
