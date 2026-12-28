import SummandsAssign1636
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
namespace Summands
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
variable {x' y' : Point G} {z' : Point H} {A' : Alphabet V} {i' k' : V.N}

def compose (f : Arrow G H) (g : Arrow H D') : Arrow G D' where
  val x := g.val (f.val x)
  df v := g.df (f.df v)
  times x y := by rw [f.times,g.times]

theorem fixed (q : Arrow G G) (b : Basis (whole G) I)
    (e : ∀ x, part G I x → q.val x = x) : ∀ x, q.val x = x := by
  have c : Cyclic.Group (fun x => q.val x = x) := by
    refine ⟨fun u => IU16410.DP.eqG (q.df u) u,q.one,?_,?_⟩
    · intro x y i j
      rw [q.times,i,j]
    intro x i
    rw [q.inverse,i]
  exact fun x => hull_le c e _ (b.2.2.2 x True.intro)

structure Retract (G H : GroupCode V) where
  put : Arrow G H
  get : Arrow H G
  back : ∀ x, get.val (put.val x) = x

theorem Retract.injective (r : Retract G H) : Function.Injective r.put.val :=
  fun x y e => (r.back x).symm.trans ((congrArg r.get.val e).trans (r.back y))

theorem retract (A : Alphabet V) (B : Sparse.Sum A.L X) (a : Abelian G) (b : Bounded G)
    (h : V.AtMost G.carrier X) : Nonempty (Retract G B.H) := by
  obtain ⟨f,c⟩ := choose A b
  obtain ⟨n,v,w⟩ := b
  obtain ⟨I,s⟩ := bounded_group a v w
  obtain ⟨l,j,m,r⟩ := IU1634.Native.Palette.inverse h
  let φ (x : Point G) := B.atom (V.ev l x.v) (mark A.L (V.ev f x.v))
  obtain ⟨q,u⟩ := assign a B.abelian s (φ:=φ)
    (fun d => B.atomD ((DF.const _ _).ev d.val) (markD ((DF.const _ _).ev d.val)))
    (fun x _ k t => by
      change power ((B.axis _).val _) _ = _
      rw [←Arrow.pow,(c x).1 _ t,Arrow.one])
  let index (i : V.obj) := Point.read G (V.ev j i)
  let ψ (i : V.obj) := readBack G A.L (V.ev f (index i).v)
  obtain ⟨p,e⟩ := Palette.free B a (φ:=ψ)
    (fun d y => readD ((DF.const _ f).ev (DG.read (G:=G) ((DF.const _ j).ev d)).val) y)
    (fun i _ => (c (index i)).2.2)
  refine ⟨⟨q,p,fixed (compose q p) s ?_⟩⟩
  intro x d
  change p.val (q.val x) = x
  rw [u _ d]
  unfold φ
  rw [e _ (ev_mem m x.mem)]
  unfold ψ index
  rw [r _ x.mem,Point.read_v]
  exact (c x).2.1

end Summands
end Interval
end IU1636.Relative
