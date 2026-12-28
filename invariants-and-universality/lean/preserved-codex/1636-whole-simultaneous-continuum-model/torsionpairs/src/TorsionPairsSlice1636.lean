import TorsionPairsTests1636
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
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace TorsionPairs
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}
open Truncation (Forms Quiet)
variable {Y' : GroupCode V} {C₁ : Cube Y' V.omega} {P₄ : Presentation V D.carrier}
  {Q₁ : Presentation V Y'.carrier} {D₁ : Factorial V} {F₁ : Forms Y' D}
open Residue (read readD)
variable {c : V.obj} {D₂ : Factorial V} {s : V.obj}
open Stitch (Late)
variable {y₁ y₂ : Point C₁.H}

def Slice (P : Presentation V G.carrier) (R : Presentation V D.carrier) (w : Bilinear G G D) :=
  ∀ {Z A} {x y : V.obj → Point G}, Family V Z A → Sample P Z A x → Sample P Z A y →
    (∀ t, Tor (x t)) → (∀ t, Tor (y t)) → Sample R Z A (fun t => w.val (x t) (y t))

def ReadsBoth (w : Bilinear G G D) :=
  ∀ H K : GroupCode V, Abelian H → Abelian K →
    V.AtMost H.carrier (V.power V.omega) → V.AtMost K.carrier (V.power V.omega) →
    ∀ v : Bilinear H K D, ∃ (p : Arrow H G) (q : Arrow K G),
      Function.Injective p.val ∧ Function.Injective q.val ∧
      ∀ x y, Tor x → Tor y → w.val (p.val x) (q.val y) = v.val x y

theorem slices (u : Displays V) (a : Abelian D) (v : Divisible D) (ld : Law P₄) :
    ∃ (G : GroupCode V) (P : Presentation V G.carrier) (w : Bilinear G G D),
      Abelian G ∧ Law P ∧ Slice P P₄ w ∧ ReadsBoth w := by
  obtain ⟨Y,Q,p,g,l,h,b⟩ := Truncation.host u a ld
  obtain ⟨L⟩ := factorial V
  obtain ⟨C⟩ := cube g V.omega
  obtain ⟨S⟩ := series L p C
  obtain ⟨w,t⟩ := sum S a v
  obtain ⟨E,P,k,_,m,d⟩ := Palette.divisible_output V
  obtain ⟨A⟩ := twist (null C.H E) k
  obtain ⟨R,j,e⟩ := Heisenberg.chart A (Palette.array_law C (V.refl_bound _) l) m (null_borel _ _)
  refine ⟨_,R,Heisenberg.pull (row A) w,swap A C.swap k,j,?_,?_⟩
  · intro Z K x y o i m r z
    exact total_plot S ld l b t o (x:=fun t => (row A).val (x t)) (y:=fun t => (row A).val (y t))
      (Law.read (Charts.fst _ _ o (e.mp i))) (Law.read (Charts.fst _ _ o (e.mp m)))
      (fun t => tor_map _ (r t)) (fun t => tor_map _ (z t))
  intro H K i y m n z
  obtain ⟨f,q,r⟩ := realize S h a v i y m n t z
  obtain ⟨_,c,ci⟩ := d H i m
  obtain ⟨_,s,si⟩ := d K y n
  refine ⟨both A f (Arrow.ofMap c),both A q (Arrow.ofMap s),?_,?_,?_⟩
  · intro x j e
    exact Point.ext (ci _ _ x.mem j.mem (congrArg Point.v (A.same.mp e).2))
  · intro x j e
    exact Point.ext (si _ _ x.mem j.mem (congrArg Point.v (A.same.mp e).2))
  intro x j u v
  simp only [Heisenberg.pull,both,Heisenberg.row_eq]
  exact r _ _ u v

theorem induced (l : Law P₁) (a : BorelSet P₁ K') (r : Restriction K' H) :
    ∃ Q : Presentation V H.carrier, Law Q ∧ ∀ {Z A} {u : V.obj → Point H},
      Sample Q Z A u ↔ Sample P₁ Z A (fun t => r.val (u t)) := by
  have b : acceptable P₁ H.carrier := by
    refine ⟨r.sub,?_⟩
    intro Z A α t u
    refine (a t (Law.read u)).congr ?_
    intro z i
    let x : Point G := ⟨_,u.2.1 z i⟩
    change K' (Point.read G x.v) ↔ V.mem x.v H.carrier
    rw [Point.read_v,r.image]
  let Q := Charts.restrict P₁ b H.unit_mem
  have e {Z A} {u : V.obj → Point H} :
      Sample Q Z A u ↔ Sample P₁ Z A (fun t => r.val (u t)) := by
    simp only [Sample,Presentation.Plot,r.inc]
    constructor
    · exact fun h => ⟨h.1,fun _ _ => r.sub _ (Point.mem _),h.2.2⟩
    exact fun h => ⟨h.1,fun _ _ => Point.mem _,h.2.2⟩
  refine ⟨Q,⟨?_,?_⟩,fun {_ _ _} => e⟩
  · intro Z A u v t i j
    apply e.mpr
    simp only [r.times]
    exact l.mul t (e.mp i) (e.mp j)
  intro Z A u t i
  apply e.mpr
  simp only [r.toArrow.inverse]
  exact l.inv t (e.mp i)
end TorsionPairs
end Interval
end IU1636.Relative
