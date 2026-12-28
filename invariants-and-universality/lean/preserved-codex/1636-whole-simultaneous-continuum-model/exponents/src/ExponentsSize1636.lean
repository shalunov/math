import ExponentsUniversal1636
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
variable {U W F L M H I J E u w z n m d e : V.obj}
namespace Exponents
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' : Point G} {i' j' k' l' : V.N}
variable {R' S' : Point G → Point H → Prop} {u' v' z' : Point H}
variable {base valid clean : Point G → Point H → Prop}
variable {D' : Tree V} {T' : Circle V} {C' : Cube T'.G D'.nodes} {L' : Paths G}

theorem Circle.two (T : Circle V) : ∃ y : Point T.G, y.v ≠ T.G.id := by
  have h := N.pos (N.next_ne (1 : V.N))
  refine ⟨T.mark 1 _ h, fun e => ?_⟩
  have v : T.mark 1 _ h = 1 := Point.ext e
  exact one_ne_zero ((T.exact_order _ h).2 1 (N.lt_next _) (by rw [first,v]))

theorem Cube.large (C : Cube T'.G D'.nodes) :
    V.AtMost (V.power V.omega) C.H.carrier := by
  obtain ⟨y,d⟩ := T'.two
  obtain ⟨r,m⟩ := V.defineRel (V.power V.omega) C.H.carrier
    (fun x f => ∀ t, V.mem t V.omega →
      (V.mem t x ↔ V.ev f (V.ordered t V.empty) = y.v)) (by cells1634)
  apply disjoint_codes m
  · intro x _
    obtain ⟨f,u,e⟩ := V.func D'.nodes T'.G.carrier
      (fun a => if V.mem (π₀ V a) x then y.v else T'.G.id)
      (by apply branch <;> cells1634)
      (fun a _ => by split;exact y.mem;exact T'.G.unit_mem)
    refine ⟨_,(C.carrier _).mpr u,fun t h => ?_⟩
    have b : V.mem V.empty D'.F := (D'.iff _).mpr
      ⟨fun _ a => (V.laws.empty_spec _ a).elim,finite_empty V⟩
    simp only [e _ (pair_mem h b),π₀_pair]
    split
    · rename_i a
      exact ⟨fun _ => rfl,fun _ => a⟩
    rename_i a
    exact ⟨fun l => (a l).elim,fun l => (d l.symm).elim⟩
  intro x z f a b _ h j
  apply V.laws.ext
  intro t
  exact ⟨fun u => (j _ ((V.laws.power_spec _ _).mp a _ u)).mpr
    ((h _ ((V.laws.power_spec _ _).mp a _ u)).mp u),
    fun u => (h _ ((V.laws.power_spec _ _).mp b _ u)).mpr
    ((j _ ((V.laws.power_spec _ _).mp b _ u)).mp u)⟩

theorem Cube.exact_size (C : Cube T'.G D'.nodes) (s : ScaleAt V T) :
    V.Equinum C.H.carrier V.omegaTwo :=
  antisymm (IU16410.ZFCModel.trans C.bound (IU16410.small_of_equinum s.2.1))
    (IU16410.ZFCModel.trans (sym_bound s.2.1) C.large)

theorem on_quotient (w : NamedStages) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧ Core M.toSets ∧
      ∃ H : GroupCode M, Abelian H ∧ Divisible H ∧ M.Equinum H.carrier M.omegaTwo ∧
      (∀ G : GroupCode M, Abelian G → M.AtMost G.carrier M.omegaTwo →
        ∃ f, IU16410.Embedding G H f) ∧
      ∀ G : GroupCode M, Abelian G → ∀ R : Point G → Point H → Prop,
        Formula R → Plane R → Single R → ∃ f, IU16410.Hom G H f ∧
          ∀ x y, R x y → M.ev f x.v = y.v := by
  obtain ⟨M,n,T,D,t,a,y,_,l⟩ := w.quotient
  obtain ⟨J⟩ := tree M
  obtain ⟨U⟩ := circle M
  obtain ⟨C⟩ := cube U.swap J.nodes
  exact ⟨M,n,⟨⟨T,t⟩,tables a,ladders l,y⟩,C.H,C.swap,C.divisible U.divisible,
    C.exact_size t,fun _ g h => C.embed g (IU16410.ZFCModel.trans h (sym_bound t.2.1)),
    fun _ g _ d p s => extend_graph g C.swap (C.divisible U.divisible) d p s⟩

end Exponents
end Interval
end IU1636.Relative
