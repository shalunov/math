import IntervalRuns1636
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

variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {α : V.obj → V.obj}

def vec (V : ZFCModel.{0}) (I : V.obj) (α : V.obj → V.obj) :=
  collect V fun z => ∃ i, V.mem i I ∧ z = V.ordered i (α i)

theorem exists_graph (d : InternalFn V α) (I : V.obj) :
    ∃ F, ∀ z, V.mem z F ↔ ∃ i, V.mem i I ∧ z = V.ordered i (α i) :=
  IU16410.Construct.replace (fun i z => z = V.ordered i (α i))
    (DP.eq (DF.here _) (DF.here1.ordered (d DF.here1)))
    (fun _ _ => ⟨_,rfl,fun _ h => h⟩)

theorem vectorsDF {φ : 𝒳 → V.obj → V.obj}
    (d : ∀ z, InternalFn V (φ z))
    (h : DF (bindC (bindC 𝒞)) (fun z => φ z.1.1 z.2)) :
    DF 𝒞 (fun z => vec V I (φ z)) :=
  collect_df (fun z p => ∃ i, V.mem i I ∧ p = V.ordered i (φ z i))
    (DP.some ((DP.mem (DF.here _) (DF.const _ I)).both (DP.eq DF.here1 ((DF.here _).ordered h))))
    (fun z => exists_graph (d z) I)

theorem value (d : InternalFn V α) (h : V.mem i I) : V.app (vec V I α) i = α i := by
  have w := collect_iff (exists_graph d I)
  apply V.laws.application
  · exact (w _).mpr ⟨i,h,rfl⟩
  intro z p
  obtain ⟨j,_,e⟩ := (w _).mp p
  obtain ⟨rfl,t⟩ := ordered_inj (M:=V) e
  exact t

theorem vector (d : InternalFn V α) (b : ∀ i, V.mem i I → V.mem (α i) X) :
    V.Map (vec V I α) I X := by
  have w := collect_iff (exists_graph d I)
  constructor
  · intro p hp
    obtain ⟨i,h,rfl⟩ := (w _).mp hp
    exact ⟨i,h,by rw [value d h]⟩
  intro i h
  rw [value d h]
  exact ⟨b i h,(w _).mpr ⟨i,h,rfl⟩⟩

theorem read (d : InternalFn V α) (b : ∀ i, V.mem i I → V.mem (α i) X)
    (h : V.mem i I) : V.ev (vec V I α) i = α i :=
  (ev_map (vector d b) h).trans (value d h)

theorem branch {P : 𝒳 → Prop} [inst : ∀ z, Decidable (P z)] {x y : 𝒳 → V.obj}
    (d : DP (bindC 𝒞) (fun z => P z.1)) (u : DF 𝒞 x) (v : DF 𝒞 y) :
    DF 𝒞 (fun z => if P z then x z else y z) := by
  apply DF.graph
  apply DP.congr ((d.both (DP.eq (DF.here _) u.up)).either (d.neg.both (DP.eq (DF.here _) v.up)))
  rintro ⟨z,b⟩
  by_cases h : P z <;> simp [h]

end Interval
end IU1636.Relative
