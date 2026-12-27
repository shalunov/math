import I8111Uniform

/-! One internal alphabet order determines all descending selectors and defaults. Exact comparison with the checked Descending and Policy predicates. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Zero
universe u
variable {M : Model.{u}}
open Classical Phase
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T : Tree M} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


def Ordered (T : Tree M) (L : M.obj) :=
  ∃ α, M.Ordinal α ∧ M.Map L T.alphabet α ∧ M.InjOn L T.alphabet

def suitable (T : Tree M) (P Q h x : M.obj) :=
  option T Q h x ∧ (M.mem h (region T P Q) → ¬M.mem h (targets T P Q) →
    Reachability.Lower M (region T P Q) (rankGraph T P Q) h (Reachability.child T h x))

def fav (T : Tree M) (P Q L h : M.obj) :=
  pick M.empty (fun x => suitable T P Q h x ∧
    ∀ y, suitable T P Q h y → ¬M.mem (read M L y) (read M L x))

def own (T : Tree M) (Q : M.obj) :=
  Chart.part M Q (fun h => Turn True (depth T h) ∧ M.mem (depth T h).v M.omega)

def selector (T : Tree M) (P Q L : M.obj) := draw M (own T Q) (fav T P Q L)

theorem suitableD (T : Tree M) (P : M.obj) (a : V C u) (b : V C v) (x : V C e) :
    D C (fun i => suitable T P (u i) (v i) (e i)) :=
  let f := Reachability.childD T b x
  let r := regionD T P a
  let g := rankGraphD T P a
  (optD T a b x).and ((b.mem r).imp ((b.mem (targetsD T P a)).neg.imp
    ((f.mem r).and ((g.rd f).mem (g.rd b)))))

theorem favD (T : Tree M) (P L : M.obj) (a : V C u) (b : V C v) :
    V C (fun i => fav T P (u i) L (v i)) := by
  apply V.pick (r:=fun i x => suitable T P (u i) (v i) x ∧
    ∀ y, suitable T P (u i) (v i) y → ¬M.mem (read M L y) (read M L x)) (V.const _)
  apply D.and (suitableD T P a.up b.up (V.last C))
  apply D.all
  exact (suitableD T P a.up.up b.up.up (V.last C.up)).imp
    ((((V.const L).rd (V.last C.up)).mem ((V.const L).rd (V.last C).up)).neg)

theorem selectorD (T : Tree M) (P L : M.obj) (a : V C u) :
    V C (fun i => selector T P (u i) L) :=
  let l := depthD T (V.last C)
  let d := partD (P:=fun _ h => Turn True (depth T h) ∧ M.mem (depth T h).v M.omega)
    a ((turnD True l).and (l.v.mem (V.const _)))
  drawD (F:=fun i => fav T P (u i) L) d (favD T P L a.up (V.last C))

theorem uniform_setup (o : Ordered T L) (v : Strategy (arena c k) True s)
    (j : Fixed.Shared c k s A z a Q w f) :
    ∃ B F, Setup c k s A z a Q w f B F (region T P Q) (rankGraph T P Q) (selector T P Q L) := by
  obtain ⟨B,F,X,G,r⟩ := Positive.region j.readback.second.1 P
  obtain ⟨rfl,rfl⟩ := region_eq r
  obtain ⟨α,ord,u,e⟩ := o
  have h := draw_spec (own T Q) (favD T P L (V.const Q) (V.root M))
  have t (x) (m : M.mem x (own T Q)) :
      Reachability.Least r.tree.tree (targets T P Q) (region T P Q) (rankGraph T P Q) L x
        (fav T P Q L x) := by
    obtain ⟨b,y,_⟩ := (turns_iff r.tree.tree True M.omega x).mp m
    exact Reachability.move_spec ord u e (r.stable.available b y)
  refine ⟨B,F,v,j,r,⟨h.maps (fun x m => (t x m).1.1.1),?_⟩,α,L,ord,u,e,?_⟩
  · intro x m
    unfold selector
    rw [h.get m]
    exact (t x m).1.1.2
  intro x m
  unfold selector
  rw [h.get m]
  exact t x m

end IU8111DC.TreeGame.Challenge.Zero
