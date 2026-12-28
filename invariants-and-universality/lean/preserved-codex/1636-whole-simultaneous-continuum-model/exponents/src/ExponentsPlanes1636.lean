import ExponentsCoordinates1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E u w z n m d e : V.obj}
namespace Exponents
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' : Point G} {i' j' k' l' : V.N}
variable {R' S' : Point G → Point H → Prop} {u' v' z' : Point H}

def Formula (R : Point G → Point H → Prop) :=
  ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {u : 𝒳 → Point G} {v : 𝒳 → Point H},
  DG 𝒞 u → DG 𝒞 v → DP 𝒞 (fun t => R (u t) (v t))

def Plane (R : Point G → Point H → Prop) :=
  R 1 1 ∧ (∀ a b x y, R a b → R x y → R (a*x) (b*y)) ∧
    ∀ a b, R a b → R a⁻¹ b⁻¹

def Single (R : Point G → Point H → Prop) := ∀ b, R 1 b → b = 1

def Defined (R : Point G → Point H → Prop) (a : Point G) := ∃ b, R a b

def Respects (R : Point G → Point H → Prop) (x : Point G) (y : Point H) :=
  ∀ n : V.N, ∀ b, R (power x n) b → b = power y n

def CodeGraph (G H : GroupCode V) (r : V.obj) (x : Point G) (y : Point H) :=
  V.atPair r x.v y.v

theorem code_formula (G H : GroupCode V) (r : V.obj) : Formula (CodeGraph G H r) :=
  fun a b => DP.atPair (DF.const _ _) a.val b.val

theorem Formula.encode (d : Formula R') :
    ∃ r, V.sub r (cross V G.carrier H.carrier) ∧ R' = CodeGraph G H r := by
  obtain ⟨r,e⟩ := V.defineRel G.carrier H.carrier
    (fun x y => R' (Point.read G x) (Point.read H y))
    (d (DG.read DF.here1) (DG.read (DF.here _)))
  refine ⟨r,?_,?_⟩
  · intro t u
    obtain ⟨a,b,c,f,w⟩ := e.1 _ u
    exact (cross_spec V _ _ _).mpr ⟨_,_,c,f,w⟩
  funext x y
  apply propext
  unfold CodeGraph
  simp only [e.2 _ _ x.mem y.mem,Point.read_v,Point.read_v]

theorem Plane.flip (h : Plane R') : Plane (fun y x => R' x y) :=
  ⟨h.1,fun _ _ _ _ => h.2.1 _ _ _ _,fun _ _ => h.2.2 _ _⟩

theorem Plane.equal (h : Plane R') (s : Single R') (a : R' x' u') (b : R' x' v') : u' = v' := by
  have t := h.2.1 _ _ _ _ (h.2.2 _ _ a) b
  rw [inv_mul_cancel] at t
  exact (inv_mul_eq_one.mp (s _ t))

theorem Plane.pow (d : Formula R') (h : Plane R') (a : R' x' u') (n : V.N) :
    R' (power x' n) (power u' n) := by
  refine N.ind (P:= fun i => R' (power x' i) (power u' i)) (d (by expo1636) (by expo1636)) ?_ ?_ n
  · rw [start,start]; exact h.1
  intro i ih
  rw [step,step]
  exact h.2.1 _ _ _ _ ih a

theorem Plane.total (d : Formula R') (h : Plane R') (s : Single R')
    (a : ∀ x, Defined R' x) :
    ∃ f, IU16410.Hom G H f ∧ ∀ x : Point G, R' x (Point.read H (V.ev f x.v)) := by
  obtain ⟨r,e⟩ := V.defineRel G.carrier H.carrier
    (fun x y => R' (Point.read G x) (Point.read H y))
    (d (DG.read DF.here1) (DG.read (DF.here _)))
  obtain ⟨f,m,l⟩ := select e (fun x _ => by
    obtain ⟨y,v⟩ := a (Point.read G x)
    exact ⟨_,y.mem,by rw [Point.read_v]; exact v⟩)
  let g (x : Point G) := Point.mk (G:=H) _ (m.2 _ x.mem).1
  have u (x : Point G) : R' x (g x) := by
    have t : R' (Point.read G x.v) (Point.read H (g x).v) := l _ x.mem
    rwa [Point.read_v,Point.read_v] at t
  refine ⟨f,⟨m,congrArg Point.v (s _ (u 1)),?_⟩,?_⟩
  · intro a b i j
    let x : Point G := ⟨a,i⟩
    let y : Point G := ⟨b,j⟩
    exact congrArg Point.v (h.equal s (u (x*y)) (h.2.1 _ _ _ _ (u x) (u y)))
  intro x
  rw [ev_map m x.mem]
  change R' x (Point.read H (g x).v)
  rw [Point.read_v]
  exact u x

end Exponents
end Interval
end IU1636.Relative
