import SummandsSplits1636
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

def readBack (G H : GroupCode V) (p : V.obj) (z : Point H) :=
  Point.read G (V.ev (π₁ V p) z.v)

def mark (H : GroupCode V) (p : V.obj) := Point.read H (π₀ V p)

def Good (x : Point G) (H : GroupCode V) (p : V.obj) :=
  Compatible x (mark H p) ∧ readBack G H p (mark H p) = x ∧
    ∀ y z, readBack G H p (y*z) = readBack G H p y * readBack G H p z

theorem readD {a : 𝒳 → V.obj} {b : 𝒳 → Point H} (d : DF 𝒞 a) (u : DG 𝒞 b) :
    DG 𝒞 (fun t => readBack G H (a t) (b t)) := DG.read ((fieldDF _ true d).ev u.val)

theorem markD {a : 𝒳 → V.obj} (d : DF 𝒞 a) :
    DG 𝒞 (fun t => mark H (a t)) := DG.read (fieldDF _ false d)

theorem goodD {a : 𝒳 → V.obj} {b : 𝒳 → Point G} (d : DF 𝒞 a) (u : DG 𝒞 b) :
    DP 𝒞 (fun t => Good (b t) H (a t)) := by
  unfold Good Compatible
  apply DP.both
  · apply DP.allN
    exact (IU16410.DP.eqG (internal_power u.up (DN.read (DF.here _))) (DG.const _ _)).imp
      (IU16410.DP.eqG (internal_power (markD d.up) (DN.read (DF.here _))) (DG.const _ _))
  apply DP.both (IU16410.DP.eqG (readD d (markD d)) u)
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  exact IU16410.DP.eqG (readD d.up.up ((DG.read DF.here1).mul (DG.read (DF.here _))))
    ((readD d.up.up (DG.read DF.here1)).mul (readD d.up.up (DG.read (DF.here _))))

def Bounded (G : GroupCode V) := ∃ n : V.N, 0 < n ∧ ∀ x : Point G, power x n = 1

theorem choose (A : Alphabet V) (a : Bounded G) :
    ∃ f, ∀ x : Point G, Good x A.L (V.ev f x.v) := by
  obtain ⟨n,h,v⟩ := a
  obtain ⟨M,s⟩ := V.map_space A.L.carrier G.carrier
  obtain ⟨r,u⟩ := V.defineRel G.carrier (cross V A.L.carrier M)
    (fun x p => Good (Point.read G x) A.L p) (goodD (DF.here _) (DG.read DF.here1))
  obtain ⟨f,m,e⟩ := select u (fun i _ => by
    obtain ⟨y,q,c,l⟩ := A.split h (v (Point.read G i))
    obtain ⟨g,d,t⟩ := V.func A.L.carrier G.carrier (fun j => (q.val (Point.read A.L j)).v)
      (q.df (DG.read (DF.input V))).val (fun _ _ => Point.mem _)
    let p := V.ordered y.v g
    have w : mark A.L p = y := by unfold p;rw [mark,π₀_pair,Point.read_v]
    have b (z : Point A.L) : readBack G A.L p z = q.val z := by
      unfold p;rw [readBack,π₁_pair,t _ z.mem,Point.read_v,Point.read_v]
    refine ⟨p,pair_mem y.mem ((s _).mpr d),?_⟩
    unfold Good
    simp only [w,b]
    exact ⟨c,l,q.times⟩)
  exact ⟨f,fun x => by rw [ev_map m x.mem];simpa only [Point.read_v] using e _ x.mem⟩

end Summands
end Interval
end IU1636.Relative
