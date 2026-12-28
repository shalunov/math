import SharpMarkedBoundedFormula
import SharpMarkedTapeUnique
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 34000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.Cross
variable {V : ZFCModel.{0}} {Par : V.obj}

def sharpBProduct : SharpBoundedFormula :=
  .someMem 1 (.someMem 3 (sharpBOrdered 2 1 0))

theorem sharp_bproduct_sat (z A B : V.obj) :
    sharpBProduct.sat V (push z (push A (V.env B))) ↔
      ∃ a b, V.mem a A ∧ V.mem b B ∧ z = V.ordered a b := by
  unfold sharpBProduct
  rw [SharpBoundedFormula.sat_someMem]
  constructor
  · rintro ⟨a,aA,as⟩
    obtain ⟨b,bB,bs⟩ := (SharpBoundedFormula.sat_someMem _ _ _).mp as
    exact ⟨a,b,aA,bB,(sharp_bordered_sat _ _ _ _).mp bs⟩
  · rintro ⟨a,b,aA,bB,zab⟩
    exact ⟨a,aA,(SharpBoundedFormula.sat_someMem _ _ _).mpr
      ⟨b,bB,(sharp_bordered_sat _ _ _ _).mpr zab⟩⟩

theorem sharp_marked_actual_product {A B : V.obj}
    (ac : sharpLiteralConstructible V Par A) (bc : sharpLiteralConstructible V Par B) :
    ∃ X, sharpLiteralConstructible V Par X ∧ V.Product A B X := by
  let U := V.sUnion (V.pair A B)
  have uc : sharpLiteralConstructible V Par U := sharp_marked_union (sharp_marked_pair ac bc)
  obtain ⟨P,pc,rP⟩ := sharp_marked_internal_power uc
  obtain ⟨Q,qc,rQ⟩ := sharp_marked_internal_power pc
  have tr := sharp_literal_constructible_transitive V Par
  let w := push A (V.env B)
  have wc (i : Nat) : sharpLiteralConstructible V Par (w i) := by
    cases i with
    | zero => exact ac
    | succ i => exact bc
  obtain ⟨X,xc,rX⟩ := sharp_marked_separation V Par Q qc sharpBProduct.compile w (fun i _ => wc i)
  refine ⟨X,xc,fun z => ?_⟩
  rw [rX]
  have frame (zQ : V.mem z Q) :
      sharpClassSat V.mem (sharpLiteralConstructible V Par) (push z w) sharpBProduct.compile ↔
      ∃ a b, V.mem a A ∧ V.mem b B ∧ z = V.ordered a b := by
    exact (sharpBProduct.absolute _ tr _ (fun n => by
      cases n with | zero => exact tr _ _ qc zQ | succ n => exact wc n)).trans
      (sharp_bproduct_sat z A B)
  constructor
  · exact fun ⟨zQ,h⟩ => (frame zQ).mp h
  · rintro ⟨a,b,aA,bB,rfl⟩
    have a' := tr _ _ ac aA
    have b' := tr _ _ bc bB
    have aU : V.mem a U := (V.laws.union_spec _ _).mpr ⟨A,(V.laws.pair_spec _ _ _).mpr (.inl rfl),aA⟩
    have bU : V.mem b U := (V.laws.union_spec _ _).mpr ⟨B,(V.laws.pair_spec _ _ _).mpr (.inr rfl),bB⟩
    have zQ : V.mem (V.ordered a b) Q := by
      apply (rQ _).mpr
      refine ⟨sharp_marked_ordered a' b',?_⟩
      change V.sub (V.pair (V.singleton a) (V.pair a b)) P
      intro x xz
      rcases (V.laws.pair_spec _ _ _).mp xz with rfl|rfl
      · exact (rP _).mpr ⟨sharp_marked_pair a' a',fun y hy =>
          (((V.laws.pair_spec _ _ _).mp hy).elim id id).symm ▸ aU⟩
      · exact (rP _).mpr ⟨sharp_marked_pair a' b',fun y hy =>
          ((V.laws.pair_spec _ _ _).mp hy).elim (fun e => e.symm ▸ aU) (fun e => e.symm ▸ bU)⟩
    exact ⟨zQ,(frame zQ).mpr ⟨a,b,aA,bB,rfl⟩⟩

def sharpBTapeEdge : SharpBoundedFormula :=
  .someMem 1 (.someMem 2 ((sharpBOrdered 2 1 0).and
    ((SharpBoundedFormula.eq 1 0).not.and
      (.someMem 4 ((sharpBAtPair 6 3 0).and (.mem 0 7))))))

theorem sharp_btape_edge_sat (z α β f B : V.obj) :
    sharpBTapeEdge.sat V (push z (push α (push β (push f (V.env B))))) ↔
      ∃ i j, V.mem i α ∧ V.mem j α ∧ z = V.ordered i j ∧ i ≠ j ∧
        ∃ t, V.mem t β ∧ V.atPair f z t ∧ V.mem t B := by
  unfold sharpBTapeEdge
  rw [SharpBoundedFormula.sat_someMem]
  constructor
  · rintro ⟨i,iα,hi⟩
    obtain ⟨j,jα,hj⟩ := (SharpBoundedFormula.sat_someMem _ _ _).mp hi
    rw [SharpBoundedFormula.sat_and,SharpBoundedFormula.sat_and,sharp_bordered_sat,
      SharpBoundedFormula.sat_someMem] at hj
    obtain ⟨eq,ne,t,tβ,qt⟩ := hj
    rw [SharpBoundedFormula.sat_and,sharp_bat_pair_sat] at qt
    exact ⟨i,j,iα,jα,eq,ne,t,tβ,qt.1,qt.2⟩
  · rintro ⟨i,j,iα,jα,eq,ne,t,tβ,ft,tB⟩
    refine ⟨i,iα,(SharpBoundedFormula.sat_someMem _ _ _).mpr ⟨j,jα,?_⟩⟩
    rw [SharpBoundedFormula.sat_and,SharpBoundedFormula.sat_and,sharp_bordered_sat,
      SharpBoundedFormula.sat_someMem]
    refine ⟨eq,ne,t,tβ,?_⟩
    rw [SharpBoundedFormula.sat_and,sharp_bat_pair_sat]
    exact ⟨ft,tB⟩

theorem sharp_marked_actual_decoded_edges {α X R β f B T g x : V.obj}
    (tape : Marked V α X R β f B T g x)
    (addressIn : sharpLiteralConstructible V B f) :
    ∃ E, sharpLiteralConstructible V B E ∧ ∀ z, V.mem z E ↔
      ∃ i j, V.mem i α ∧ V.mem j α ∧ z = V.ordered i j ∧ V.mem (V.app g i) (V.app g j) := by
  have αc := sharp_literal_constructible_all_ordinals V B tape.addresses.square.1
  have βc := sharp_literal_constructible_all_ordinals V B tape.addresses.ord
  have Bc := sharp_marked_own_parameter tape.addresses.ord tape.bounded
  obtain ⟨X',xc,p⟩ := sharp_marked_actual_product αc αc
  have Eq : X' = X := V.laws.ext _ _ fun z => (p z).trans (tape.addresses.square.2.1 z).symm
  have Xc := Eq ▸ xc
  have tr := sharp_literal_constructible_transitive V B
  let w := push α (push β (push f (V.env B)))
  have wc (i : Nat) : sharpLiteralConstructible V B (w i) := by
    cases i with
    | zero => exact αc
    | succ i =>
      cases i with
      | zero => exact βc
      | succ i => cases i with | zero => exact addressIn | succ n => exact Bc
  obtain ⟨E,ec,rE⟩ := sharp_marked_separation V B X Xc sharpBTapeEdge.compile w (fun i _ => wc i)
  refine ⟨E,ec,fun z => ?_⟩
  rw [rE]
  have spec (zx : V.mem z X) :
      sharpClassSat V.mem (sharpLiteralConstructible V B) (push z w) sharpBTapeEdge.compile ↔
        ∃ i j, V.mem i α ∧ V.mem j α ∧ z = V.ordered i j ∧ i ≠ j ∧
          ∃ t, V.mem t β ∧ V.atPair f z t ∧ V.mem t B := by
    exact (sharpBTapeEdge.absolute _ tr _ (fun n => by
      cases n with | zero => exact tr _ _ Xc zx | succ n => exact wc n)).trans
        (sharp_btape_edge_sat z α β f B)
  constructor
  · rintro ⟨zx,h⟩
    obtain ⟨i,j,ii,ji,rfl,ne,t,tβ,ft,tB⟩ := (spec zx).mp h
    exact ⟨i,j,ii,ji,rfl,((tape.bit _ _ ii ji).mp ((map_at tape.addresses.map ft).symm ▸ tB)).elim
      id (fun h => (ne h.1).elim)⟩
  · rintro ⟨i,j,ii,ji,rfl,m⟩
    have zx := (tape.addresses.square.2.1 _).mpr ⟨i,j,ii,ji,rfl⟩
    have t := tape.addresses.map.2 _ zx
    have ne : i ≠ j := fun e => by
      subst j
      exact not_self m
    exact ⟨zx,(spec zx).mpr ⟨i,j,ii,ji,rfl,ne,_,t.1,t.2,(tape.bit _ _ ii ji).mpr (.inl m)⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
