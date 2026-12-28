import CyclicFactorial1636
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
namespace Cyclic
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}

def Sequence (G : GroupCode V) (U J : V.obj) :=
  V.Map U V.omega (V.power G.carrier) ∧ V.Map J V.omega (V.power G.carrier) ∧
    (∀ n : V.N, Group (part G (V.ev U n.val)) ∧ Basis (part G (V.ev U n.val)) (V.ev J n.val)) ∧
    (∀ n : V.N, V.sub (V.ev U n.val) (V.ev U n.next.val)) ∧
    ∀ x : Point G, ∃ n : V.N, V.mem x.v (V.ev U n.val)

theorem basisDP (G : GroupCode V) {u f : 𝒳 → V.obj} (d : DF 𝒞 u) (a : DF 𝒞 f) :
    DP 𝒞 (fun t => Basis (part G (u t)) (f t)) := by
  apply DP.both (DP.sub a (DF.const _ _))
  apply DP.both
  · apply IU16410.DP.allG
    exact (DP.mem (DG.read (G:=G) (DF.here _)).val a.up).imp
      (DP.mem (DG.read (G:=G) (DF.here _)).val d.up)
  apply DP.both (independentDP G a)
  apply IU16410.DP.allG
  exact (DP.mem (DG.read (G:=G) (DF.here _)).val d.up).imp (varying a.up (DG.read (DF.here _)))

theorem enumerate (D : Factorial V) (d : Definable K') :
    ∃ U, V.Map U V.omega (V.power G.carrier) ∧
    ∀ i : V.N, part G (V.ev U i.val) = Slice K' (D.val i) := by
  obtain ⟨r,h⟩ := V.defineRel V.omega (V.power G.carrier)
    (fun i A => ∀ x : Point G, part G A x ↔ K' (power x (D.val (N.read V i)))) (by
      apply IU16410.DP.allG
      exact (DP.mem (DG.read (G:=G) (DF.here _)).val DF.here1).iff
        (d (internal_power (DG.read (DF.here _)) (D.df (DN.read DF.here2)))))
  obtain ⟨U,m,e⟩ := select h (fun i _ => by
    have j : Definable (Slice K' (D.val (N.read V i))) :=
      fun a => d (internal_power a (DN.const _ _))
    obtain ⟨A,v,k⟩ := Definable.code (B':=Slice K' (D.val (N.read V i))) j
    refine ⟨A,(V.laws.power_spec _ _).mpr v,fun x => ?_⟩
    rw [←k]
    exact Iff.rfl)
  refine ⟨U,m,fun i => ?_⟩
  rw [ev_map m i.nat]
  funext x
  have v := e _ i.nat x
  rw [N.read_val] at v
  exact propext v

theorem cyclic_exhaustion (g : Abelian G) : ∃ U J, Sequence G U J := by
  obtain ⟨F,u,f,c⟩ := denominators g
  obtain ⟨D⟩ := factorial V
  have b := hull_group (partD G F)
  obtain ⟨U,m,e⟩ := enumerate D b.1
  obtain ⟨r,a⟩ := V.defineRel V.omega (V.power G.carrier)
    (fun i J => Basis (part G (V.ev U i)) J)
    (basisDP G ((DF.const _ U).ev DF.here1) (DF.here _))
  obtain ⟨J,l,q⟩ := select a (fun i w => by
    let n : V.N := ⟨i,w⟩
    obtain ⟨I,k⟩ := slices g (partD G F) f (D.pos n)
    exact ⟨I,(V.laws.power_spec _ _).mpr k.1,by rw [←e n] at k;exact k⟩)
  refine ⟨U,J,m,l,?_,?_,?_⟩
  · intro n
    rw [ev_map l n.nat]
    exact ⟨by rw [e n];exact slice_group g b _,q _ n.nat⟩
  · intro n
    refine below_raw (G:=G) ((V.laws.power_spec _ _).mp (ev_mem m n.nat)) ?_
    rw [e n,e n.next,D.step]
    exact slice_mono b _ _
  intro x
  obtain ⟨n,h,k⟩ := c x
  obtain ⟨i,t⟩ := D.divides h
  refine ⟨n,?_⟩
  change part G (V.ev U n.val) x
  rw [e n,t]
  exact slice_mono b n i x k

end Cyclic
end Interval
end IU1636.Relative
