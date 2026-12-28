import NativeGarden1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}
variable {v : Scale V} {D : Orders v}

variable {G : Set V.obj} {o F x j y : V.obj}
variable {R S : V.obj}

theorem rows_lower (r : Rows V T R S) (n : V.Next V.omegaTwo T) :
    V.AtMost T (V.power V.omegaOne) := by
  have a := inf_one V
  have b := inf_two V
  have u := V.laws.omegaTwo_spec
  have l := u.1.1.1 _ u.2.1
  have y : V.AtMost V.omegaTwo (V.power V.omegaOne) := by
    obtain ⟨X,sub,_,i⟩ := critical_size u (V.cantor _)
    exact IU16410.ZFCModel.trans i (sub_bound sub)
  obtain ⟨M,m⟩ := V.map_space V.omegaOne V.omegaTwo
  let P := fun i f => ∀ x z, V.atPair f x z → V.atPair S z x ∧ V.atPair R i z
  obtain ⟨U,w⟩ := V.defineRel T M P (by unfold P; slots1634)
  have k : V.AtMost T M := by
    apply disjoint_codes w
    · intro i hi
      obtain ⟨L,t⟩ := V.defineRel V.omegaOne V.omegaTwo
        (fun x z => V.atPair S z x ∧ V.atPair R i z) (by slots1634)
      obtain ⟨f,fm,d⟩ := select t (by
        intro x hx
        obtain ⟨z,hz,_,j,k⟩ := r.high _ _ _ hi (l _ hx) (zero_two V)
        exact ⟨_,hz,j,k⟩)
      refine ⟨_,(m _).mpr fm,?_⟩
      intro x z h
      rw [← map_at fm h]
      exact d _ (pair_domain fm h).1
    intro i j f hi hj hf c d
    by_contra ne
    obtain ⟨Z,sz,p⟩ := r.apart _ _ hi hj ne
    have fm := (m _).mp hf
    have e : V.AtMost V.omegaOne Z := by
      refine ⟨f,⟨fm.1,?_⟩,?_⟩
      · intro x hx
        have g := (fm.2 _ hx).2
        exact ⟨p _ (c _ _ g).2 (d _ _ g).2,g⟩
      intro x y hx hy eq
      exact r.unique _ _ _ (fm.2 _ hx).1 (l _ hx) (l _ hy) (c _ _ (fm.2 _ hx).2).1
        (eq.symm ▸ (c _ _ (fm.2 _ hy).2).1)
    exact smaller V.laws.omegaOne_spec.1 V.laws.omegaOne_spec.2.1 (IU16410.ZFCModel.trans e sz)
  obtain ⟨Z,z⟩ := V.cartesian V.omegaOne V.omegaTwo
  obtain ⟨c,o,e⟩ := V.laws.choice (V.power V.omegaOne)
  rcases ord_compare o n.1.1 with h|h
  · exact IU16410.ZFCModel.trans (sub_bound h) (sym_bound e)
  apply False.elim
  apply smaller n.1 n.2.1
  apply IU16410.ZFCModel.trans k
  apply small_sets a (IU16410.ZFCModel.trans
    (product_low z b (sub_bound l) (V.refl_bound _)) y) _ b
    (IU16410.ZFCModel.trans (IU16410.small_of_equinum e) (next_low n h))
  intro f hf
  have fm := (m _).mp hf
  refine ⟨?_,graph_size fm⟩
  intro t ht
  obtain ⟨_,x,rfl⟩ := fm.1 _ ht
  exact (z _).mpr ⟨_,_,x,(fm.2 _ x).1,rfl⟩

def Prepared (V : ZFCModel.{0}) (T : V.obj) :=
  V.Next V.omegaTwo T ∧ V.Equinum (V.power V.omega) V.omegaOne ∧
    V.CountablePower V.omegaTwo ∧ V.Equinum (V.power V.omegaOne) T ∧
    V.Equinum (V.power V.omegaTwo) T ∧ ∃ R S, Rows V T R S

theorem prepare (a : D.Choices) :
    Prepared (model _ _ _ (block_scale a).1) (inc a.minimal.right (base V) v.c) := by
  have i := block_scale a
  let E := model _ _ _ i.1
  have h := ((a.minimal.factor _ _).mp a.top₀).2
  obtain ⟨R,S,f⟩ := quot_rows (D:=D) _ h i.1
  have l := rows_lower f i.2.2.1
  have u := chain_power D.ground_codes.locks (plain_chain D).1 (inf_two V)
    (higher (inf_two V) v.third.1) (sub_bound (v.third.1.1.1.1 _ v.third.1.2.1))
    (V.refl_bound V.omegaTwo) v.third.2 (block_size v) _ h i.1
  have m := power_mono (M:=E) (sub_bound (E.laws.omegaTwo_spec.1.1.1 _ E.laws.omegaTwo_spec.2.1))
  have b := product_upper D.ground_codes.locks (unit_code V) _ (singleBox _) (block_closed v)
    (unit_ccc V) (base_top v) (omegaInf V) (inf_one V) v.first (unit_size V (inf_one V)) _ h i.1
  exact ⟨i.2.2.1,antisymm (M:=E) b (cantor_lower E),
    count_power_lift _ (block_closed v) _ h (count_second v),
    antisymm (M:=E) (IU16410.ZFCModel.trans m u) l,
    antisymm (M:=E) u (IU16410.ZFCModel.trans l m),R,S,f⟩
end Lock
end
end IU1634.Native
