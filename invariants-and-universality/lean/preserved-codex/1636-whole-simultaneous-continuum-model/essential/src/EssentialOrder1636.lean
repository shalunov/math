import EssentialMax1636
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
namespace Essential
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
open TorsionPairs (Tor tor)
variable {B' : Sparse.Sum G I} {p' : Presentation V D.carrier} {i₁ i₂ i₃ : V.N}
open TorsionPairs (All)
open Rational (Clear through div_sum proj powers kernel equalizer)
variable {B₁ : Sparse.Sum C.G I} {T₁ : Circle V} {B₂ : Sparse.Sum T₁.G I}

def Same (x : Point G) (y : Point H) :=
  ∀ n : V.N, power x n = 1 ↔ power y n = 1

theorem mark (T₁ : Circle V) (x : Point G) (t : Tor x) :
    ∃ y : Point T₁.G, Same x y := by
  obtain ⟨d,v⟩ := (trivial G).period x
  obtain ⟨n,u,h⟩ := t
  have p := (v.bound u h).1
  refine ⟨T₁.mark 1 _ p,?_⟩
  intro i
  constructor
  · intro a
    obtain ⟨k,rfl⟩ := v.2 _ a
    rw [Exponents.mul,(T₁.exact_order _ p).1,Exponents.unit]
  intro a
  obtain ⟨k,rfl⟩ := (T₁.exact_order _ p).mult p a
  rw [Exponents.mul,show power x d = 1 from v.1,Exponents.unit]

theorem marks (T₁ : Circle V) (s : V.sub I G.carrier) (u : Included (part G I) Tor) :
    ∃ f, ∀ x : Point G, part G I x → Same x (Residue.read T₁.G f x) := by
  obtain ⟨_,t⟩ := V.defineRel I T₁.G.carrier
    (fun x y => Same (Point.read G x) (Point.read T₁.G y)) (by
      apply DP.allN
      apply DP.iff <;> expo1636)
  obtain ⟨f,m,e⟩ := select t (fun x b => by
    let z : Point G := ⟨x,s _ b⟩
    obtain ⟨y,l⟩ := mark T₁ z (u z b)
    refine ⟨_,y.mem,?_⟩
    change Same (Point.read G z.v) _
    rw [Point.read_v,Point.read_v]
    exact l)
  refine ⟨f,fun x h => ?_⟩
  have b := e _ h
  rw [Point.read_v] at b
  rw [Residue.read,ev_map m h]
  exact b

open Stitch
theorem assign (a : Abelian G) (b : Abelian H) (v : Divisible H)
    {S : Point G → Point H → Prop} (d : Formula S)
    (i : Separate (fun t => t=1) S) (h : ∀ x y, S x y → Same x y) :
    ∃ p : Arrow G H, ∀ x y, S x y → p.val x = y := by
  let F (x : Point G) (y : Point H) := x=1 ∧ y=1
  have fd : Formula F := fun l k =>
    (IU16410.DP.eqG l (DG.const _ _)).both (IU16410.DP.eqG k (DG.const _ _))
  have z : Plane F := by
    refine ⟨⟨rfl,rfl⟩,?_,?_⟩
    · rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
      exact ⟨one_mul _,one_mul _⟩
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨inv_one,inv_one⟩
  have m := meetings (F':=F) (trivial G).1 d (fun _ _ r => r.1) i
    (fun x y r n t => ⟨t,(h _ _ r n).mp t⟩)
  have j : Single (Closure F S) := Stitch.complete fd z (fun _ r => r.2) d
    (fun x y z w _ _ => ⟨commutatorElement_eq_one_iff_mul_comm.mpr (a x z),
      commutatorElement_eq_one_iff_mul_comm.mpr (b y w)⟩) m
  obtain ⟨_,l,u⟩ := extend_graph a b v (Closure.formula fd d) (Closure.plane _ _) j
  exact ⟨Arrow.ofMap l,fun x y r =>
    Point.ext ((ev_map l.1 x.mem).symm.trans (u _ _ (Closure.seed r)))⟩
end Essential
end Interval
end IU1636.Relative
