import SignsCancel1636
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
namespace Signs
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
open Cyclic (Arrow part partD)
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
open Normalized (Internal Regular)
open Summands (compose)
variable {C : Cube G V.omega} {i' j' n m : V.N} {u w v l s : V.obj}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
variable {x' y' z' : Point G} {p' : Point C.H} {T : Closure.Self V}
variable {𝒟 : Type} {𝒲 : V.Ctx 𝒟}
open FiniteForm (Triple)
open Values (Linear)
variable {D E : GroupCode V} {B : Cube D V.omega} {L : Cube H V.omega}
variable {R : Presentation V D.carrier}
variable {i j k n m r s : V.N}
variable {x y z : Point C.H}
variable {f g : V.N → Point D}

structure Schedule (V : ZFCModel.{0}) (X : V.obj) (b : V.N → V.obj → V.obj) where
  val : V.obj → V.N → V.obj
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x : 𝒳 → V.obj} {n : 𝒳 → V.N},
    DF 𝒞 x → DN 𝒞 n → DF 𝒞 (fun z => val (x z) (n z))
  typed : ∀ x, V.mem x X → ∀ n, V.mem (val x n) X
  zero : ∀ x, V.mem x X → val x 0 = x
  more : ∀ x, V.mem x X → ∀ n, val x n.next = b n (val x n)

theorem schedule {b : V.N → V.obj → V.obj}
    (d : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {i : 𝒳 → V.N} {x : 𝒳 → V.obj},
      DN 𝒞 i → DF 𝒞 x → DF 𝒞 (fun z => b (i z) (x z)))
    (m : ∀ i x, V.mem x X → V.mem (b i x) X) : Nonempty (Schedule V X b) := by
  obtain ⟨f,p,e⟩ := V.func (cross V V.omega X) X (fun z => b (topN V z) (π₁ V z))
    (d (topD (DF.input V)) (fieldDF V true (DF.input V))) (by
      intro z a
      obtain ⟨i,x,_,u,rfl⟩ := (cross_spec V _ _ _).mp a
      rw [π₁_pair]
      exact m _ _ u)
  obtain ⟨Y,y⟩ := V.map_space V.omega X
  obtain ⟨r,h⟩ := V.defineRel X Y (fun x g =>
    V.ev g V.empty = x ∧ ∀ i : V.N, V.ev g i.next.val = V.ev f (V.ordered i.val (V.ev g i.val)))
    (by
      apply DP.both (by cells1634)
      apply DP.allN
      have a := DN.read (DF.here (bindC (bindC (singleC V))))
      exact DP.eq (DF.here1.ev a.next) ((DF.const _ f).ev (DF.ordered a (DF.here1.ev a))))
  obtain ⟨w,k,o⟩ := select h (fun x a => by
    obtain ⟨g,u,t⟩ := TorsionPairs.recurse a p
    exact ⟨g,(y _).mpr u,t⟩)
  have t (x) (u : V.mem x X) (i : V.N) : V.mem (V.ev (V.ev w x) i.val) X :=
    ev_mem ((y _).mp (ev_mem k u)) i.nat
  refine ⟨⟨fun x i => V.ev (V.ev w x) i.val,fun a n => ((DF.const _ _).ev a).ev n,t,?_,?_⟩⟩
  · intro x u
    rw [ev_map k u]
    exact (o x u).1
  intro x u i
  have l := t x u i
  rw [ev_map k u] at l ⊢
  rw [(o x u).2,e _ (pair_mem i.nat l)]
  simp only [topN,π₀_pair,π₁_pair,N.read_val]

end Signs
end Interval
end IU1636.Relative
