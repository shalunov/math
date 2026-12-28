import ExponentsTorsion1636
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

def Divisible (G : GroupCode V) := ∀ d : V.N, 0 < d → ∀ x : Point G, ∃ y, power y d = x

def Order (x : Point G) (d : V.N) :=
  power x d = 1 ∧ ∀ i : V.N, i < d → power x i = 1 → i = 0

namespace Circle
variable (T : Circle V)

theorem divisible : Divisible T.G := by
  intro d hd x
  obtain ⟨a,p,hp,hx⟩ := T.repr x
  refine ⟨T.mark a (p*d) (mul_pos hp hd),?_⟩
  rw [T.repeat_mark]
  apply Point.ext
  rw [hx]
  exact (same (mul_pos hp hd) hp).mpr (Cross.exact_value (by ac_rfl))

theorem exact_order (d : V.N) (hd : 0 < d) : Order (T.mark 1 d hd) d := by
  constructor
  · rw [T.repeat_mark]
    exact Point.ext ((multiple_zero _ d hd).trans T.unit.symm)
  intro i hi h
  rw [T.repeat_mark,one_mul] at h
  have t := (same hd zero_lt_one).mp
    ((congrArg Point.v h).trans T.unit)
  unfold Cross at t
  rw [mul_one,mul_one,zero_mul] at t
  exact t.small hi

theorem growing : ∃ f, V.Map f V.omega T.G.carrier ∧
    ∀ i : V.N, Order (Point.read T.G (V.ev f i.val)) i.next := by
  obtain ⟨f,m,e⟩ := V.func V.omega T.G.carrier
    (fun x => fraction (1 : V.N) (N.read V x).next)
    (fractionD (DN.const _ _) (DN.read (DF.input V)).next)
    (fun x _ => T.mem _ _ (N.pos (N.next_ne _)))
  refine ⟨f,m,fun i => ?_⟩
  rw [e _ i.nat,N.read_val]
  have l := N.pos (N.next_ne i)
  change Order (Point.read T.G (T.mark 1 i.next l).v) _
  rw [Point.read_v]
  exact T.exact_order _ _
end Circle

def Decodes (G : GroupCode V) (k : V.obj) (d : V.N) :=
  V.Map k G.carrier G.carrier ∧
  (∀ x : Point G, power (Point.read G (V.ev k x.v)) d = x) ∧
  V.ev k G.id = G.id

theorem choose_root (h : Divisible G) (u : 0 < i') : ∃ k, Decodes G k i' := by
  obtain ⟨r,e⟩ := V.defineRel G.carrier G.carrier
    (fun x y => (power (Point.read G y) i').v = x ∧ (x = G.id → y = G.id))
    (by apply DP.both
        · exact DP.eq (internal_power (DG.read (DF.here _)) (DN.const _ i')).val DF.here1
        cells1634)
  obtain ⟨k,m,s⟩ := select e (fun x hx => by
    by_cases a : x = G.id
    · subst x
      refine ⟨_,G.unit_mem,?_,fun _ => rfl⟩
      change (power (Point.read G (1 : Point G).v) i').v = _
      rw [Point.read_v,unit]
      rfl
    obtain ⟨y,v⟩ := h i' u ⟨x,hx⟩
    exact ⟨y.v,y.mem,by rw [Point.read_v,v],fun d => (a d).elim⟩)
  refine ⟨k,m,fun x => ?_,?_⟩
  · rw [ev_map m x.mem]
    exact Point.ext (s _ x.mem).1
  rw [ev_map m G.unit_mem]
  exact (s _ G.unit_mem).2 rfl

theorem countable_divisible (V : ZFCModel.{0}) :
    ∃ G : GroupCode V, V.AtMost G.carrier V.omega ∧ Abelian G ∧ Divisible G ∧
      (∀ d : V.N, 0 < d → ∃ x : Point G, Order x d) ∧
      ∃ f, V.Map f V.omega G.carrier ∧
        ∀ i : V.N, Order (Point.read G (V.ev f i.val)) i.next := by
  obtain ⟨T⟩ := circle V
  exact ⟨T.G,T.count,T.swap,T.divisible,fun d u => ⟨_,T.exact_order d u⟩,T.growing⟩

end Exponents
end Interval
end IU1636.Relative
