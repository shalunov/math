import LabelledRelative1636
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
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Exponents
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' : Point G} {i' j' k' l' : V.N}

def Orbit (G : GroupCode V) (x w : V.obj) :=
  V.ev w V.empty = G.id ∧ ∀ i : V.N,
    V.ev w i.next.val = V.ev G.mul (V.ordered (V.ev w i.val) x)

theorem orbit (x : Point G) :
    ∃ w, V.Map w V.omega G.carrier ∧ Orbit G x.v w := by
  obtain ⟨D,d,m⟩ := G.binary
  obtain ⟨f,h,e⟩ := V.func G.carrier G.carrier
    (fun y => V.ev G.mul (V.ordered y x.v)) (by ev16410)
    (fun y u => ev_mem m ((d _).mpr ⟨y,_,u,x.mem,rfl⟩))
  obtain ⟨w,v,r⟩ := V.iterate h G.unit_mem
  refine ⟨w,v,(ev_map v V.laws.infinity.1.1).trans (map_at v r.1),?_⟩
  intro i
  rw [ev_map v i.next.nat,ev_map v i.nat]
  have p := (v.2 _ i.nat).1
  exact (V.run_eval h v r _ i.nat).trans ((ev_map h p).symm.trans (e _ p))

theorem schedule (G : GroupCode V) :
    ∃ f, ∀ x : Point G, V.Map (V.ev f x.v) V.omega G.carrier ∧ Orbit G x.v (V.ev f x.v) := by
  obtain ⟨B,b⟩ := V.map_space V.omega G.carrier
  obtain ⟨r,h⟩ := V.defineRel G.carrier B (Orbit G) (by
    unfold Orbit
    apply DP.both
    · ev16410
    apply DP.allN
    apply DP.eq
    · exact (DF.here1).ev ((DN.read (DF.here _)).next)
    · exact (DF.const _ _).ev (((DF.here1).ev (DN.read (DF.here _))).ordered (DF.here2)))
  obtain ⟨f,m,s⟩ := select h (fun x hx => by
    obtain ⟨w,v,o⟩ := orbit (Point.mk (G:=G) x hx)
    exact ⟨w,(b _).mpr v,o⟩)
  refine ⟨f,fun x => ?_⟩
  rw [ev_map m x.mem]
  exact ⟨(b _).mp (m.2 _ x.mem).1,s _ x.mem⟩

def power (x : Point G) (n : V.N) : Point G :=
  ⟨_,ev_mem ((schedule G).choose_spec x).1 n.nat⟩

theorem internal_power {u : 𝒳 → Point G} {v : 𝒳 → V.N} (a : DG 𝒞 u) (b : DN 𝒞 v) :
    DG 𝒞 (fun t => power (u t) (v t)) :=
  ((DF.const _ _).ev a.val).ev b

@[simp] theorem start (x : Point G) : power x 0 = 1 :=
  Point.ext ((schedule G).choose_spec x).2.1

theorem step (x : Point G) (n : V.N) : power x n.next = power x n * x := by
  obtain ⟨D,d,m⟩ := G.binary
  exact Point.ext ((((schedule G).choose_spec x).2.2 n).trans
    (ev_map m ((d _).mpr ⟨_,_,(power x n).mem,x.mem,rfl⟩)))

end Exponents
end Interval
end IU1636.Relative
