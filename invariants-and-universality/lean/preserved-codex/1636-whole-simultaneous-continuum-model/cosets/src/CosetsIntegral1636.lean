import CosetsRing1636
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
namespace Cosets
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic

open Expansion

variable {μ : V.obj → V.obj → V.obj → V.obj}

structure Integral (V : ZFCModel.{0}) (X o : V.obj) (μ : V.obj → V.obj → V.obj → V.obj) where
  G : GroupCode V
  carrier : G.carrier = X
  point : G.id = o
  plus : ∀ x y : Point G, (x*y).v = μ V.one x.v y.v
  neg : ∀ x y : Point G, (x⁻¹).v = μ V.two x.v y.v
  prod : Product G
  mul : ∀ x y, (prod.br x y).v = μ V.empty x.v y.v

theorem integral (h : Algebra V K A B e L E X o μ)
    (t : ∀ x y z, V.mem x X → V.mem y X → V.mem z X → μ V.empty (μ V.empty x y) z = o) :
    Nonempty (Integral V X o μ) := by
  have p := h.closed V.one ((h.alphabet _).mpr (.inr (.inl rfl)))
  have n := h.closed V.two ((h.alphabet _).mpr (.inr (.inr (.inl rfl))))
  obtain ⟨a,c,l,r,i,left,right,_⟩ := h.laws
  have d : Data V X o (μ V.one) (fun x => μ V.two x x) :=
    ⟨Expansion.binary h.df _,fun u => Expansion.binary h.df V.two u u,p,
      fun _ b => n b b,h.mem,a,fun x b => (c _ _ h.mem b).trans (l x b),
      fun _ b => (c _ _ (n b b) b).trans (i _ b)⟩
  obtain ⟨G,rfl,rfl,u,v⟩ := d.group
  let b (x y : Point G) : Point G := ⟨_,h.prod x.mem y.mem⟩
  have plus (x y : Point G) : (x*y).v = μ V.one x.v y.v := u _ _ x.mem y.mem
  have m (x y) : (b x y).v = μ V.empty x.v y.v := rfl
  refine ⟨⟨G,rfl,rfl,plus,fun x y => (v _ x.mem).trans (r _ _ x.mem y.mem).symm,
    ⟨?_,b,fun a b => Expansion.binary h.df _ a.val b.val,?_,?_,?_⟩,m⟩⟩
  · intro x y
    apply Point.ext
    rw [plus,plus,c _ _ x.mem y.mem]
  · intro x y z
    apply Point.ext
    rw [m,plus,plus,m,m,right _ _ _ x.mem y.mem z.mem]
  · intro x y z
    apply Point.ext
    rw [m,plus,plus,m,m,left _ _ _ x.mem y.mem z.mem]
  intro x y z
  exact ⟨Point.ext (t _ _ _ x.mem y.mem z.mem),
    Point.ext ((h.assoc z.mem x.mem y.mem).symm.trans (t _ _ _ z.mem x.mem y.mem))⟩

theorem ofFits {H : V.obj} (a : Alphabet V.toSets V.empty L)
    (h : Expansion.Fits V.toSets V.empty A B e L E X o H M)
    (u : ¬ FailsTriple V.toSets V.empty A B e L E) :
    Nonempty (Integral V X o (act V H)) := by
  obtain ⟨g,r⟩ := to_algebra (.inl rfl) a h
  apply integral g
  intro x y z i j k
  rw [←r.same (g.prod i j) k,←r.same i j]
  exact Classical.byContradiction (fun l => u ⟨_,_,_,_,h,_,_,_,i,j,k,l⟩)
end Cosets
end Interval
end IU1636.Relative
