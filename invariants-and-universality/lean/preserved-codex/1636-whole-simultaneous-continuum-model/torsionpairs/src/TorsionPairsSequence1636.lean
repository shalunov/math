import TorsionPairsResidual1636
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

def Run (L : Factorial V) (p : Forms Y' D) (w : Bilinear G H D) (s c : V.obj) :=
  (∀ x y, eval D (V.ev s V.empty) x y = w.val x y) ∧
  ∀ n : V.N, Invariant G H D (L.val n) (V.ev s n.val) ∧
    Valid G H L p n (V.ev s n.val) (take V c n (V.ev s n.val)) ∧
    ∀ x : Point G, ∀ y : Point H, eval D (V.ev s n.next.val) x y =
      remove L p c n (V.ev s n.val) x y

theorem sequence (L : Factorial V) (h : Truncation.Reads F₁) (d : Abelian D)
    (v : Divisible D) (a : Abelian G) (b : Abelian H)
    (l : V.AtMost G.carrier (V.power V.omega)) (m : V.AtMost H.carrier (V.power V.omega))
    (w : Bilinear G H D) : ∃ s c, Run L F₁ w s c := by
  obtain ⟨X,r⟩ := V.map_space (cross V G.carrier H.carrier) D.carrier
  obtain ⟨f,u,t⟩ := write (u:=w.val) w.df r
  obtain ⟨c,k⟩ := choices G H L F₁ X
  obtain ⟨s,g,o,z⟩ := iterate (T:=fun n j (x : Point G) (y : Point H) => remove L F₁ c n j x y)
    (fun i e x y => (evalD e x y).mul (F₁.df (L.df i)
      (Residue.readD (fieldDF _ false (takeD i e)) x)
      (Residue.readD (fieldDF _ true (takeD i e)) y)).inv) r u
  have j (i : V.N) (p : Invariant G H D (L.val i) (V.ev s i.val)) :
      Valid G H L F₁ i (V.ev s i.val) (take V c i (V.ev s i.val)) := by
    let y : Bilinear G H D := ⟨eval D (V.ev s i.val),fun u v => evalD (DF.const _ _) u v,
      p.1,p.2.1⟩
    obtain ⟨q,u,e⟩ := Truncation.correct h d v a b l m y (i':=L.val i) p.2.2 (L.pos i.next)
    exact k _ _ (ev_mem g i.nat) q u e
  have e (i : V.N) : Invariant G H D (L.val i) (V.ev s i.val) := by
    refine N.ind (P:=fun n => Invariant G H D (L.val n) (V.ev s n.val))
      (invariantD G H D (L.df (DN.read (DF.input _)))
        ((DF.const _ _).ev (DN.read (DF.input _)))) ?_ (fun n b => update d b (j n b) (z n)) i
    change Invariant G H D (L.val 0) (V.ev s V.empty)
    simp only [Invariant,o,L.zero,t,Exponents.first]
    refine ⟨w.left,w.right,?_⟩
    rintro x y rfl rfl
    exact (Residue.left w 1).one
  exact ⟨_,_,by rw [o];exact t,fun n => ⟨e n,j n (e n),z n⟩⟩
end TorsionPairs
end Interval
end IU1636.Relative
