import StitchGraph1636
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
namespace Stitch
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic
open Cosets
open scoped commutatorElement
variable {R' S' F' L' P' : Point G → Point H → Prop} {u' v' w' : Point H}

variable {s : Cosets.Layer G} {t : Cosets.Layer H}

def Row (s : Cosets.Layer G) (t : Cosets.Layer H) (a r : V.obj) :=
  Plane (CodeGraph G H r) ∧ Single (CodeGraph G H r) ∧ Single (Rev (CodeGraph G H r)) ∧
    Included (part G a) (Defined (CodeGraph G H r)) ∧
    Matched s t (CodeGraph G H r) (CodeGraph G H r) (CodeGraph G H r)

theorem rowDP (s : Cosets.Layer G) (t : Cosets.Layer H) (A : V.obj) :
    DP (bindC (bindC (singleC V))) (fun z => Row s t (V.ev A z.1.2) z.2) := by
  unfold Row Single Rev Included Defined Matched CodeGraph part
  apply DP.both (planeDP _ _ (DF.here _))
  apply DP.both
  · expo1636
  apply DP.both
  · expo1636
  apply DP.both
  · expo1636
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  apply DP.imp (by expo1636)
  apply DP.imp (by expo1636)
  exact DP.atPair DF.here4
    (s.df (DG.read DF.here3) (DG.read DF.here1)).val
    (t.df (DG.read DF.here2) (DG.read (DF.here _))).val

theorem choose (e : ∀ n : V.N, ∃ R, Along s t (part G (V.ev A n.val)) R) :
    ∃ f, V.Map f V.omega (V.power (cross V G.carrier H.carrier)) ∧
    ∀ n : V.N, Along s t (part G (V.ev A n.val)) (CodeGraph G H (V.ev f n.val)) := by
  obtain ⟨L,h⟩ := V.defineRel V.omega (V.power (cross V G.carrier H.carrier))
    (fun i r => Row s t (V.ev A i) r) (rowDP s t A)
  obtain ⟨f,m,u⟩ := select h (by
    intro i a
    obtain ⟨R,d⟩ := e ⟨i,a⟩
    obtain ⟨r,b,rfl⟩ := Formula.encode (R':=R) d.formula
    exact ⟨_,(V.laws.power_spec _ _).mpr b,d.plane,d.single,d.inj,d.covers,d.product⟩)
  refine ⟨f,m,fun n => ?_⟩
  rw [ev_map m n.nat]
  obtain ⟨p,j,k,b,v⟩ := u _ n.nat
  exact ⟨code_formula _ _ _,p,j,k,b,v⟩

abbrev record (G H : GroupCode V) (f : V.obj) (n : V.N) := CodeGraph G H (V.ev f n.val)

theorem realize_row (a : Exhaustion s.K A B)
    (e : ∀ n : V.N, Along s t (part G (V.ev A n.val)) (record G H f n))
    (x : Point G) :
    ∃ w, V.Map w V.omega H.carrier ∧
      ∃ n : V.N, ∀ i : V.N, n ≤ i → record G H f i x (point H w i.val) := by
  obtain ⟨n,b⟩ := a.covers x
  obtain ⟨L,h⟩ := V.defineRel V.omega H.carrier
    (fun i y => n ≤ N.read V i → record G H f (N.read V i) x (Point.read H y))
    (by unfold record CodeGraph;expo1636)
  obtain ⟨w,m,u⟩ := select h (by
    intro i _
    by_cases l : n ≤ N.read V i
    · obtain ⟨y,r⟩ := (e _).covers x (a.mono l x b)
      exact ⟨_,y.mem,fun _ => by rw [Point.read_v];exact r⟩
    exact ⟨_,H.unit_mem,fun g => (l g).elim⟩)
  refine ⟨w,m,n,fun i v => ?_⟩
  unfold point
  rw [ev_map m i.nat]
  have k := u _ i.nat
  rw [N.read_val] at k
  exact k v
end Stitch
end Interval
end IU1636.Relative
