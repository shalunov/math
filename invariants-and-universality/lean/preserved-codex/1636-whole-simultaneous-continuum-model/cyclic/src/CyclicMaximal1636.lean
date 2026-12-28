import CyclicUnions1636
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

theorem internal_maximal {P : V.obj → Prop} (X : V.obj) (d : DP (singleC V) P)
    (e : P V.empty) (u : ∀ L, Line V L → (∀ i, V.mem i L → V.sub i X ∧ P i) → P (V.sUnion L)) :
    ∃ I, V.sub I X ∧ P I ∧ ∀ J, V.sub J X → P J → V.sub I J → V.sub J I := by
  obtain ⟨Q,f⟩ := V.defineSet (V.power X) P d
  have g (t) : V.mem t Q ↔ V.sub t X ∧ P t := by rw [f,V.laws.power_spec]
  obtain ⟨L,b,w,j⟩ := maximal (R:=fun x y => V.sub x y ∨ V.sub y x) Q
    (by cells1634) (fun _ _ _ _ q => Or.symm q)
  have r (i) (a : V.mem i L) := (g _).mp (b i a)
  have k : Line V L := by
    have v (Y) : V.sub V.empty Y := fun _ a => (V.laws.empty_spec _ a).elim
    refine ⟨⟨V.empty,j _ ((g _).mpr ⟨v _,e⟩) (fun _ _ => .inl (v _))⟩,?_⟩
    intro i t a c
    by_cases m : i=t
    · subst i;exact .inl (fun _ h => h)
    exact w i t a c m
  refine ⟨V.sUnion L,?_,u L k r,?_⟩
  · intro x a
    obtain ⟨i,m,o⟩ := (V.laws.union_spec _ _).mp a
    exact (r i m).1 _ o
  intro J s a l
  have z := j J ((g _).mpr ⟨s,a⟩) (fun i c => .inr (fun y q =>
    l _ ((V.laws.union_spec _ _).mpr ⟨i,c,q⟩)))
  exact fun x h => (V.laws.union_spec _ _).mpr ⟨J,z,h⟩

def By (B : Point G → Prop) (I : V.obj) :=
  Independent (part G I) ∧ Pure B (Hull (part G I))

theorem trivial (G : GroupCode V) : Group (fun x : Point G => x=1) :=
  ⟨fun u => IU16410.DP.eqG u (DG.const _ _),rfl,fun _ _ a b => by rw [a,b,mul_one],
    fun _ a => by rw [a,inv_one]⟩

theorem by_empty (B : Point G → Prop) : By B V.empty := by
  refine ⟨fun _ h => (V.laws.empty_spec _ h).elim,?_⟩
  intro x i _ h
  have v := hull_le (K':=part G V.empty) (trivial G) (fun _ a => (V.laws.empty_spec _ a).elim) _ h
  exact ⟨1,(hull_group (partD _ _)).one,(unit _).trans v.symm⟩

theorem below_raw (u : V.sub X G.carrier) (t : Included (part G X) (part G Y)) : V.sub X Y :=
  fun x h => t ⟨x,u _ h⟩ h

theorem bounded_max (b : Group B') :
    ∃ I, V.sub I G.carrier ∧ Included (part G I) B' ∧ By B' I ∧
      ∀ J, V.sub J G.carrier → Included (part G J) B' → By B' J →
        Included (part G I) (part G J) → Included (part G J) (part G I) := by
  obtain ⟨X,h,rfl⟩ := Definable.code (B':=B') b.1
  obtain ⟨I,q,r,m⟩ := internal_maximal (P:=By (part G X)) X
    ((independentDP G (DF.input V)).both (pureDP (partD G X) (DF.input V)))
    (by_empty _) (fun _ u v => ⟨independent_union u (fun i e => (v i e).2.1),
      pure_union u (fun i e => (v i e).2.2)⟩)
  have l : V.sub I G.carrier := fun _ z => h _ (q _ z)
  exact ⟨I,l,fun _ e => q _ e,r,fun J s f a t _ z =>
    m J (below_raw s f) a (below_raw l t) _ z⟩

end Cyclic
end Interval
end IU1636.Relative
