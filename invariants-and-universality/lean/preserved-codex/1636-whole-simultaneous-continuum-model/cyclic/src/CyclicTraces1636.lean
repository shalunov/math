import CyclicLifts1636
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

def Trace (B K : Point G → Prop) (x : Point G) := B x ∧ Hull K x

def Full (B : Point G → Prop) (n : V.N) (K : Point G → Prop) :=
  Independent K ∧ ∀ y, Hull K y ↔ Hull (Trace B K) (power y n)

theorem traceD (b : Definable B') (k : Definable K') : Definable (Trace B' K') :=
  fun a => (b a).both ((hull_group k).1 a)

theorem trace_mono (b : Point G → Prop) (d : Included K' C') : Included (Trace b K') (Trace b C') :=
  fun _ h => ⟨h.1,mono d _ h.2⟩

theorem varying {f : 𝒳 → V.obj} {x : 𝒳 → Point G} (a : DF 𝒞 f) (d : DG 𝒞 x) :
    DP 𝒞 (fun t => Hull (part G (f t)) (x t)) :=
  hullDP (DP.mem (DG.read (G:=G) (DF.here _)).val a.up.up) d

theorem traceHullDP (b : Definable B') {f : 𝒳 → V.obj} {x : 𝒳 → Point G}
    (a : DF 𝒞 f) (d : DG 𝒞 x) :
    DP 𝒞 (fun t => Hull (Trace B' (part G (f t))) (x t)) :=
  hullDP ((b (DG.read (DF.here _))).both (varying a.up.up (DG.read (DF.here _)))) d

theorem fullDP (b : Definable B') (n : V.N) {f : 𝒳 → V.obj} (d : DF 𝒞 f) :
    DP 𝒞 (fun t => Full B' n (part G (f t))) := by
  apply DP.both (independentDP G d)
  apply IU16410.DP.allG
  exact (varying d.up (DG.read (DF.here _))).iff
    (traceHullDP b d.up (internal_power (DG.read (DF.here _)) (DN.const _ n)))

theorem trace_union (h : Line V L) (b : Definable B') (x : Point G) :
    Hull (Trace B' (along G L)) x ↔ ∃ i, V.mem i L ∧ Hull (Trace B' (part G i)) x := by
  let U (i) := Hull (Trace B' (part G i))
  have m {i j} (u : V.sub i j) : Included (U i) (U j) :=
    mono (trace_mono B' (fun _ t => u _ t))
  let Q (y) := ∃ i, V.mem i L ∧ U i y
  have a (i) : Group (U i) := hull_group (traceD b (partD _ _))
  have r : Group Q := by
    refine ⟨?_,?_,?_,?_⟩
    · intro _ _ _ u
      apply DP.some
      exact (DP.mem (DF.here _) (DF.const _ _)).both (traceHullDP b (DF.here _) u.up)
    · obtain ⟨i,e⟩ := h.1
      exact ⟨i,e,(a _).one⟩
    · rintro _ _ ⟨i,e,y⟩ ⟨j,f,z⟩
      rcases h.2 i j e f with u|u
      · exact ⟨j,f,(a _).times (m u _ y) z⟩
      exact ⟨i,e,(a _).times y (m u _ z)⟩
    rintro _ ⟨i,e,y⟩
    exact ⟨i,e,(a _).inv y⟩
  constructor
  · refine hull_le r ?_ x
    rintro y ⟨e,f⟩
    obtain ⟨i,t,u⟩ := hull_stable h f
    exact ⟨i,t,seed ⟨e,u⟩⟩
  rintro ⟨i,e,f⟩
  exact mono (trace_mono B' (below e)) _ f

theorem full_union (h : Line V L) (b : Definable B')
    (a : ∀ i, V.mem i L → Full B' i' (part G i)) : Full B' i' (along G L) := by
  refine ⟨independent_union h (fun _ e => (a _ e).1),fun x => ?_⟩
  rw [trace_union h b]
  constructor
  · intro e
    obtain ⟨i,t,p⟩ := hull_stable h e
    exact ⟨i,t,((a _ t).2 x).mp p⟩
  rintro ⟨i,t,p⟩
  exact mono (below t) _ (((a _ t).2 _).mpr p)

end Cyclic
end Interval
end IU1636.Relative
