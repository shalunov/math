import CyclicCyclicStep1636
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

def Line (V : ZFCModel.{0}) (L : V.obj) :=
  (∃ i, V.mem i L) ∧ ∀ i j, V.mem i L → V.mem j L → V.sub i j ∨ V.sub j i

abbrev along (G : GroupCode V) (L : V.obj) := part G (V.sUnion L)
theorem along_iff : along G L x' ↔ ∃ i, V.mem i L ∧ part G i x' := V.laws.union_spec _ _
theorem below (e : V.mem i L) : Included (part G i) (along G L) :=
  fun _ b => along_iff.mpr ⟨_,e,b⟩

theorem hull_union (h : Line V L) (p : Definable K') :
    Hull (fun y => along G L y ∧ K' y) x' ↔
      ∃ i, V.mem i L ∧ Hull (fun y => part G i y ∧ K' y) x' := by
  let B (i) (y : Point G) := part G i y ∧ K' y
  let Q (x : Point G) := ∃ i, V.mem i L ∧ Hull (B i) x
  have a (i) : Group (Hull (B i)) := hull_group (fun d => (partD _ _ d).both (p d))
  have d : Group Q := by
    refine ⟨?_,?_,?_,?_⟩
    · intro _ _ _ u
      apply DP.some
      apply DP.both (DP.mem (DF.here _) (DF.const _ _))
      apply hullDP _ u.up
      exact (DP.mem (DG.read (G:=G) (DF.here _)).val DF.here2).both (p (DG.read (DF.here _)))
    · obtain ⟨i,b⟩ := h.1
      exact ⟨i,b,(a i).one⟩
    · rintro _ _ ⟨i,b,x⟩ ⟨j,c,y⟩
      rcases h.2 _ _ b c with u|u
      · exact ⟨j,c,(a j).times (mono (K':=B i) (fun _ e => ⟨u _ e.1,e.2⟩) _ x) y⟩
      exact ⟨i,b,(a i).times x (mono (K':=B j) (fun _ e => ⟨u _ e.1,e.2⟩) _ y)⟩
    rintro _ ⟨i,b,x⟩
    exact ⟨i,b,(a i).inv x⟩
  constructor
  · refine hull_le d ?_ _
    rintro y ⟨u,t⟩
    obtain ⟨i,b,x⟩ := along_iff.mp u
    exact ⟨i,b,seed ⟨x,t⟩⟩
  rintro ⟨i,b,x⟩
  exact mono (K':=B i) (fun _ e => ⟨below b _ e.1,e.2⟩) _ x

theorem hull_stable (h : Line V L) (e : Hull (along G L) x') :
    ∃ i, V.mem i L ∧ Hull (part G i) x' := by
  have p : Definable (fun x : Point G => x=x) := fun a => IU16410.DP.eqG a a
  obtain ⟨i,u,w⟩ := (hull_union (K':=fun x : Point G => x=x) h p).mp (mono (K':=along G L) (fun _ a => ⟨a,rfl⟩) _ e)
  exact ⟨i,u,mono (K':=fun x => part G i x ∧ x=x) (fun _ a => a.1) _ w⟩

theorem independent_union (h : Line V L)
    (d : ∀ i, V.mem i L → Independent (part G i)) : Independent (along G L) := by
  intro x b n e
  obtain ⟨i,t,u⟩ := along_iff.mp b
  have w : Definable (fun y => ¬ y=x) := fun a => (IU16410.DP.eqG a (DG.const _ _)).neg
  obtain ⟨j,f,k⟩ := (hull_union h w).mp e
  rcases h.2 _ _ t f with g|g
  · exact d j f x (g _ u) n k
  exact d i t x u n (mono (K':=Without (part G j) x) (fun _ l => ⟨g _ l.1,l.2⟩) _ k)

theorem pure_union (h : Line V L)
    (d : ∀ i, V.mem i L → Pure B' (Hull (part G i))) : Pure B' (Hull (along G L)) := by
  intro x n a e
  obtain ⟨i,t,u⟩ := hull_stable h e
  obtain ⟨y,g,k⟩ := d i t x n a u
  exact ⟨y,mono (below t) _ g,k⟩

end Cyclic
end Interval
end IU1636.Relative
