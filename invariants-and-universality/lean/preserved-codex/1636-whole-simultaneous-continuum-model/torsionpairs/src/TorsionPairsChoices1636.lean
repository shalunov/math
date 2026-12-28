import TorsionPairsTables1636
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

def Linear (G H : GroupCode V) (p : V.obj) :=
  ∀ x y : Point G, Residue.read H p (x*y) = Residue.read H p x * Residue.read H p y

theorem linD (G H : GroupCode V) {p : 𝒳 → V.obj}
    (a : DF 𝒞 p) : DP 𝒞 (fun z => Linear G H (p z)) := by
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  exact IU16410.DP.eqG (readD a.up.up ((DG.read DF.here1).mul (DG.read (DF.here _))))
    ((readD a.up.up (DG.read DF.here1)).mul (readD a.up.up (DG.read (DF.here _))))

theorem encode (q : Arrow G H) :
    ∃ f, V.Map f G.carrier H.carrier ∧ Linear G H f ∧ ∀ x, Residue.read H f x = q.val x := by
  obtain ⟨f,m,e⟩ := V.func G.carrier H.carrier (fun x => (q.val (Point.read G x)).v)
    (q.df (DG.read (DF.input V))).val (fun _ _ => Point.mem _)
  have h (x : Point G) : Residue.read H f x = q.val x := by
    rw [Residue.read,e _ x.mem,Point.read_v,Point.read_v]
  exact ⟨f,m,by simp only [Linear,h];exact q.times,h⟩

def Valid (G H : GroupCode V) (L : Factorial V) (p : Forms Y' D)
    (n : V.N) (f r : V.obj) :=
  Linear G Y' (π₀ V r) ∧ Linear H Y' (π₁ V r) ∧
  ∀ x : Point G, ∀ y : Point H, power x (L.val n.next) = 1 → power y (L.val n.next) = 1 →
    (p.val (L.val n)).val (Residue.read Y' (π₀ V r) x) (Residue.read Y' (π₁ V r) y) = eval D f x y

theorem validD (G H : GroupCode V) (L : Factorial V) (p : Forms Y' D)
    {i : 𝒳 → V.N} {f r : 𝒳 → V.obj} (e : DN 𝒞 i) (a : DF 𝒞 f) (b : DF 𝒞 r) :
    DP 𝒞 (fun t => Valid G H L p (i t) (f t) (r t)) := by
  apply DP.both (linD _ _ (fieldDF _ false b))
  apply DP.both (linD _ _ (fieldDF _ true b))
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  apply DP.imp (IU16410.DP.eqG (internal_power (DG.read DF.here1)
    (L.df e.next.up.up)) (DG.const _ _))
  apply DP.imp (IU16410.DP.eqG (internal_power (DG.read (DF.here _))
    (L.df e.next.up.up)) (DG.const _ _))
  exact IU16410.DP.eqG (p.df (L.df e.up.up) (readD (fieldDF _ false b.up.up) (DG.read DF.here1))
    (readD (fieldDF _ true b.up.up) (DG.read (DF.here _))))
      (evalD a.up.up (DG.read DF.here1) (DG.read (DF.here _)))

def take (V : ZFCModel.{0}) (c : V.obj) (n : V.N) (f : V.obj) :=
  V.ev c (V.ordered n.val f)

theorem takeD {i : 𝒳 → V.N} {f : 𝒳 → V.obj} (e : DN 𝒞 i) (a : DF 𝒞 f) :
    DF 𝒞 (fun t => take V c (i t) (f t)) := (DF.const _ c).ev ((DF.valN e).ordered a)

theorem choices (G H : GroupCode V) (L : Factorial V) (p : Forms Y' D) (X : V.obj) :
    ∃ c, ∀ n : V.N, ∀ f, V.mem f X → ∀ (q : Arrow G Y') (r : Arrow H Y'),
      (∀ x y, power x (L.val n.next) = 1 → power y (L.val n.next) = 1 →
        (p.val (L.val n)).val (q.val x) (r.val y) = eval D f x y) →
      Valid G H L p n f (take V c n f) := by
  obtain ⟨A,s⟩ := V.map_space G.carrier Y'.carrier
  obtain ⟨B,t⟩ := V.map_space H.carrier Y'.carrier
  obtain ⟨_,m,_⟩ := V.func G.carrier Y'.carrier _ (DF.const _ _) (fun _ _ => Y'.unit_mem)
  obtain ⟨_,b,_⟩ := V.func H.carrier Y'.carrier _ (DF.const _ _) (fun _ _ => Y'.unit_mem)
  obtain ⟨c,u,k⟩ := totalize (R:=fun z r => Valid G H L p (topN V z) (π₁ V z) r)
    (validD G H L p (topD DF.here1) (fieldDF V true DF.here1) (DF.here _))
    (cross V V.omega X) (cross V A B) (pair_mem ((s _).mpr m) ((t _).mpr b))
  refine ⟨c,?_⟩
  intro n f h q r w
  obtain ⟨a,ma,la,qa⟩ := encode q
  obtain ⟨d,md,ld,rd⟩ := encode r
  have j := pair_mem n.nat h
  rw [take,ev_map u j]
  have g := k _ j
  simp only [topN,π₀_pair,N.read_val,π₁_pair] at g
  apply g
  refine ⟨_,pair_mem ((s _).mpr ma) ((t _).mpr md),?_⟩
  simp only [Valid,π₀_pair,π₁_pair,qa,rd]
  exact ⟨la,ld,w⟩
end TorsionPairs
end Interval
end IU1636.Relative
