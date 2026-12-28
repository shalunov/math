import CyclicTraceStep1636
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

theorem zorn {P : V.obj → Prop} (X : V.obj) (d : DP (singleC V) P)
    (n : ∃ I, V.sub I X ∧ P I) (u : ∀ L, Line V L → (∀ i, V.mem i L → V.sub i X ∧ P i) → P (V.sUnion L)) :
    ∃ I, V.sub I X ∧ P I ∧ ∀ J, V.sub J X → P J → V.sub I J → V.sub J I := by
  let Q (I) := I=V.empty ∨ P I
  have h : DP (singleC V) Q := (DP.eq (DF.input V) (DF.const _ _)).either d
  have a (L) (l : Line V L) (b : ∀ i, V.mem i L → V.sub i X ∧ Q i) : Q (V.sUnion L) := by
    obtain ⟨U,v⟩ := V.defineSet L P d
    have w : V.sUnion U = V.sUnion L := by
      apply V.laws.ext
      intro x
      rw [V.laws.union_spec,V.laws.union_spec]
      constructor
      · rintro ⟨i,s,e⟩
        exact ⟨i,((v i).mp s).1,e⟩
      rintro ⟨i,s,e⟩
      exact ⟨i,(v _).mpr ⟨s,(b i s).2.resolve_left (nonempty_set e)⟩,e⟩
    rw [←w]
    by_cases c : ∃ i, V.mem i U
    · exact .inr (u U ⟨c,fun i j s t => l.2 i j ((v _).mp s).1 ((v _).mp t).1⟩
        (fun i s => ⟨(b i ((v _).mp s).1).1,((v _).mp s).2⟩))
    left
    apply V.laws.ext
    intro x
    rw [V.laws.union_spec]
    exact iff_of_false (fun ⟨i,s,_⟩ => c ⟨i,s⟩) (V.laws.empty_spec _)
  obtain ⟨I,s,k,w⟩ := internal_maximal X h (.inl rfl) a
  have t (J) (m : V.sub J X) (p : P J) := w J m (.inr p)
  refine ⟨I,s,?_,t⟩
  rcases k with rfl|k
  · obtain ⟨J,m,p⟩ := n
    have q := t J m p (fun _ e => (V.laws.empty_spec _ e).elim)
    have r : J = V.empty := V.laws.ext _ _ (fun _ => ⟨q _,fun e => (V.laws.empty_spec _ e).elim⟩)
    exact r ▸ p
  exact k

theorem slices (g : Abelian G) (b : Definable B') (f : Free B') (p : 0 < i') :
    ∃ J, Basis (Slice (Hull B') i') J := by
  obtain ⟨J,t,h,v⟩ := zorn (P:=fun j => Full B' i' (part G j)) G.carrier
    (fullDP b i' (DF.input V)) (full_zero g b f p)
    (fun _ l w => full_union l b (fun _ e => (w _ e).2))
  have a (x) (e : B' x) : Hull (part G J) x := by
    by_contra m
    obtain ⟨y,c,d⟩ := h.step g b (partD _ _) f p e m
    obtain ⟨U,u,r⟩ := Definable.code (B':=Insert (part G J) y) (insertD (partD _ _) y)
    rw [r] at c d
    have i : Included (part G J) (part G U) := by rw [←r];exact fun _ k => .inl k
    exact m (mono (K':=part G U) (fun _ k => v U u c (below_raw t i) _ k) _ d)
  have e : Trace B' (part G J) = B' := by
    funext x
    exact propext ⟨And.left,fun k => ⟨k,a _ k⟩⟩
  have r := h.eq
  rw [e] at r
  rw [←r]
  exact ⟨J,t,fun _ l => seed l,h.1,fun _ l => l⟩

end Cyclic
end Interval
end IU1636.Relative
