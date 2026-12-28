import CyclicTraces1636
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

theorem Free.omit (f : Free B') (b : B' x') (k : Included K' B') (m : ¬K' x')
    (h : Hull K' (power x' i')) : i'=0 :=
  f _ b i' (mono (K':=K') (fun y t => ⟨k y t,fun e => m (e ▸ t)⟩) _ h)

theorem Free.nontorsion (f : Free B') (d : Definable B') (b : B' x') (p : 0 < i') :
    power x' i' ≠ 1 := by
  intro t
  exact p.ne' (f _ b _ (by rw [t];exact (hull_group (withoutD d _)).one))

theorem full_zero (g : Abelian G) (d : Definable B') (f : Free B') (p : 0 < i') :
    ∃ J, V.sub J G.carrier ∧ Full B' i' (part G J) := by
  obtain ⟨J,l,h,k,v⟩ := torsion_basis g p
  have a := hull_le (torsion g i') h
  have j : Included (Trace B' (part G J)) (fun x => x = 1) :=
    fun _ u => (f.nontorsion d u.1 p (a _ u.2)).elim
  refine ⟨J,l,k,fun x => ⟨fun y => ?_,fun u => v _ (hull_le (trivial G) j _ u)⟩⟩
  rw [show power x i' = 1 from a _ y]
  exact (hull_group (traceD d (partD _ _))).one

theorem Full.eq (h : Full B' i' K') :
    Hull K' = Slice (Hull (Trace B' K')) i' := funext (fun _ => propext (h.2 _))

theorem trace_eq (d : Definable C') (f : Free B') (p : 0 < i') (e : Included C' B')
    (h : Hull K' = Slice (Hull C') i') : Trace B' K' = C' := by
  funext x
  apply propext
  constructor
  · rintro ⟨u,v⟩
    rw [h] at v
    exact Classical.byContradiction fun k => p.ne' (f.omit u e k v)
  intro u
  refine ⟨e _ u,?_⟩
  rw [h]
  exact (hull_group d).pow (seed u) i'

theorem Full.step (g : Abelian G) (b : Definable B') (d : Definable K')
    (f : Free B') (p : 0 < i') (h : Full B' i' K') (a : B' x') (m : ¬ Hull K' x') :
    ∃ z, Full B' i' (Insert K' z) ∧ Hull (Insert K' z) x' := by
  have j : Definable (Trace B' K') := traceD b d
  have r := hull_group j
  obtain ⟨z,t,w⟩ := pivot g r p x'
  have u : Included (Trace B' K') B' := fun _ q => q.1
  have ne : ¬Trace B' K' x' := fun e => m e.2
  have y := w.free g r (fun _ q => f.omit a u ne q)
  rw [←h.eq] at y
  have c : Definable (Insert (Trace B' K') x') := insertD j x'
  have o : Hull (Insert K' z) = Slice (Hull (Insert (Trace B' K') x')) i' := by
    rw [plus_hull g d,plus_hull g j,w.equality g r,h.eq]
  have l : Included (Insert (Trace B' K') x') B' := by
    rintro _ (v|rfl)
    · exact v.1
    exact a
  have v := trace_eq c f p l o
  refine ⟨z,⟨free_step d h.1 y g,fun t => ?_⟩,?_⟩
  · rw [v,o];exact Iff.rfl
  rw [o]
  exact (hull_group c).pow (seed (.inr rfl)) i'

end Cyclic
end Interval
end IU1636.Relative
