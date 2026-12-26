import InternalHeisenberg16410

/-! Exact same-model central axis and the two canonical generator maps
of the Heisenberg group. The original printed cross-commutator table
is produced from the actual internal incidence pairing. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7300000

namespace IU16410.CentralPool.Heisenberg
open ZFCModel
open SINMetric (product_mem inverse_mem inverse_product)
variable {M : ZFCModel.{0}}

def centralAxis (A B : GroupCode M) (z : M.obj) : M.obj := triple M A.id B.id z

def rowAxis (B Z : GroupCode M) (a : M.obj) : M.obj := triple M a B.id Z.id

def columnAxis (A Z : GroupCode M) (b : M.obj) : M.obj := triple M A.id b Z.id

theorem centralAxis_mem {A B Z S : GroupCode M} {f z : M.obj}
    (W : Realization A B Z f S) (hz : M.mem z Z.carrier) :
    M.mem (centralAxis A B z) S.carrier :=
  (W.carrier _).mpr ⟨A.id,B.id,z,A.unit_mem,B.unit_mem,hz,rfl⟩

theorem rowAxis_mem {A B Z S : GroupCode M} {f a : M.obj}
    (W : Realization A B Z f S) (ha : M.mem a A.carrier) :
    M.mem (rowAxis B Z a) S.carrier :=
  (W.carrier _).mpr ⟨a,B.id,Z.id,ha,B.unit_mem,Z.unit_mem,rfl⟩

theorem columnAxis_mem {A B Z S : GroupCode M} {f b : M.obj}
    (W : Realization A B Z f S) (hb : M.mem b B.carrier) :
    M.mem (columnAxis A Z b) S.carrier :=
  (W.carrier _).mpr ⟨A.id,b,Z.id,A.unit_mem,hb,Z.unit_mem,rfl⟩

theorem centralAxis_central {A B Z S : GroupCode M} {f z : M.obj}
    (W : Realization A B Z f S) (bi : Bilinear A B Z f) (comm : Abelian Z) (hz : M.mem z Z.carrier) :
    S.central (centralAxis A B z) := by
  refine ⟨centralAxis_mem W hz,fun x hx => ?_⟩
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := (W.carrier x).mp hx
  unfold centralAxis
  rw [W.mul _ _ _ _ _ _ A.unit_mem B.unit_mem hz ha hb hc,
    W.mul _ _ _ _ _ _ ha hb hc A.unit_mem B.unit_mem hz,
    unitL A ha,unitL B hb,unitR A ha,unitR B hb,eval_left_unit bi hb,eval_right_unit bi ha,
    unitR Z (product_mem Z hz hc),unitR Z (product_mem Z hc hz),comm z c hz hc]

theorem centralAxis_ne {A B Z S : GroupCode M} {f z : M.obj}
    (W : Realization A B Z f S) (h : z ≠ Z.id) : centralAxis A B z ≠ S.id := by
  rw [W.unit]
  intro e
  exact h (ordered_inj (ordered_inj e).2).2

theorem cross_commutator {A B Z S : GroupCode M} {f a b : M.obj}
    (W : Realization A B Z f S) (bi : Bilinear A B Z f)
    (ha : M.mem a A.carrier) (hb : M.mem b B.carrier) :
    S.comm (rowAxis B Z a) (columnAxis A Z b) = centralAxis A B (eval f a b) := by
  let u := rowAxis B Z a
  let v := columnAxis A Z b
  have um := rowAxis_mem W ha
  have vm := columnAxis_mem W hb
  have forward : S.prod u v = triple M a b (eval f a b) := by
    unfold u v rowAxis columnAxis
    rw [W.mul _ _ _ _ _ _ ha B.unit_mem Z.unit_mem A.unit_mem hb Z.unit_mem,
      unitR A ha,unitL B hb,unitL Z Z.unit_mem,unitL Z (eval_mem bi ha hb)]
  have reverse : S.prod v u = triple M a b Z.id := by
    unfold u v rowAxis columnAxis
    rw [W.mul _ _ _ _ _ _ A.unit_mem hb Z.unit_mem ha B.unit_mem Z.unit_mem,
      unitL A ha,unitR B hb,unitL Z Z.unit_mem,eval_left_unit bi B.unit_mem,unitL Z Z.unit_mem]
  have center : S.prod (centralAxis A B (eval f a b)) (S.prod v u) = triple M a b (eval f a b) := by
    rw [reverse]
    unfold centralAxis
    have q := eval_mem bi ha hb
    rw [W.mul _ _ _ _ _ _ A.unit_mem B.unit_mem q ha hb Z.unit_mem,
      unitL A ha,unitL B hb,unitR Z q,eval_left_unit bi hb,unitR Z q]
  have zm := centralAxis_mem W (eval_mem bi ha hb)
  have vu := product_mem S vm um
  change S.prod (S.prod u v) (S.prod (S.inverse u) (S.inverse v)) = _
  rw [← inverse_product S vm um,forward,← center,
    assoc S zm vu (inverse_mem S vu),invR S vu,unitR S zm]

private def Trip (M : ZFCModel.{0}) (z a b c : M.obj) :=
  ∃ v, v = M.ordered b c ∧ z = M.ordered a v

private theorem dTrip (M : ZFCModel.{0}) (z a b c : Nat) :
    M.D (fun s => Trip M (s z) (s a) (s b) (s c)) := by unfold Trip; sets16410

private theorem trip_iff (z a b c : M.obj) : Trip M z a b c ↔ z = triple M a b c :=
  ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩

theorem row_map {A B Z S : GroupCode M} {f I a : M.obj}
    (W : Realization A B Z f S) (am : M.Map a I A.carrier) :
    ∃ r, M.Map r I S.carrier ∧ ∀ i, M.mem i I → M.app r i = rowAxis B Z (M.app a i) := by
  obtain ⟨r,hr⟩ := M.relate I S.carrier (push a (push B.id (M.env Z.id)))
    (fun s => ∃ x, M.atPair (s 2) (s 0) x ∧ Trip M (s 1) x (s 3) (s 4))
    (D.some ((D.atPair M 6 1 0).both (dTrip M 2 0 7 8)))
  change M.Rel I S.carrier r (fun i z => ∃ x, M.atPair a i x ∧ Trip M z x B.id Z.id) at hr
  obtain ⟨l,lm,read⟩ := select hr (fun i hi => ⟨_,rowAxis_mem W (am.2 _ hi).1,_,(am.2 _ hi).2,
    (trip_iff _ _ _ _).mpr rfl⟩)
  refine ⟨l,lm,fun i hi => ?_⟩
  obtain ⟨x,p,q⟩ := read i hi
  exact ((trip_iff _ _ _ _).mp q).trans (congrArg (rowAxis B Z) (map_at am p).symm)

theorem column_map {A B Z S : GroupCode M} {f J b : M.obj}
    (W : Realization A B Z f S) (bm : M.Map b J B.carrier) :
    ∃ r, M.Map r J S.carrier ∧ ∀ i, M.mem i J → M.app r i = columnAxis A Z (M.app b i) := by
  obtain ⟨r,hr⟩ := M.relate J S.carrier (push b (push A.id (M.env Z.id)))
    (fun s => ∃ x, M.atPair (s 2) (s 0) x ∧ Trip M (s 1) (s 3) x (s 4))
    (D.some ((D.atPair M 6 1 0).both (dTrip M 2 7 0 8)))
  change M.Rel J S.carrier r (fun i z => ∃ x, M.atPair b i x ∧ Trip M z A.id x Z.id) at hr
  obtain ⟨l,lm,read⟩ := select hr (fun i hi => ⟨_,columnAxis_mem W (bm.2 _ hi).1,_,(bm.2 _ hi).2,
    (trip_iff _ _ _ _).mpr rfl⟩)
  refine ⟨l,lm,fun i hi => ?_⟩
  obtain ⟨x,p,q⟩ := read i hi
  exact ((trip_iff _ _ _ _).mp q).trans (congrArg (columnAxis A Z) (map_at bm p).symm)

theorem guest_incidence {A B Z S : GroupCode M} {f I J E a b z : M.obj}
    (W : Realization A B Z f S) (bi : Bilinear A B Z f)
    (am : M.Map a I A.carrier) (bm : M.Map b J B.carrier)
    (tableHit : ∀ i j, M.mem i I → M.mem j J → M.atPair E i j → eval f (M.app a i) (M.app b j) = z)
    (tableMiss : ∀ i j, M.mem i I → M.mem j J → ¬M.atPair E i j → eval f (M.app a i) (M.app b j) = Z.id) :
    ∃ l r, GuestIncidence S I J E (centralAxis A B z) l r := by
  obtain ⟨l,lm,lr⟩ := row_map W am
  obtain ⟨r,rm,rr⟩ := column_map W bm
  refine ⟨l,r,lm,rm,?_ ,?_⟩
  · intro i j hi hj yes
    rw [lr i hi,rr j hj,cross_commutator W bi (am.2 _ hi).1 (bm.2 _ hj).1,tableHit i j hi hj yes]
  · intro i j hi hj no
    rw [lr i hi,rr j hj,cross_commutator W bi (am.2 _ hi).1 (bm.2 _ hj).1,tableMiss i j hi hj no,W.unit]
    rfl

end IU16410.CentralPool.Heisenberg

#print axioms IU16410.CentralPool.Heisenberg.centralAxis_central
#print axioms IU16410.CentralPool.Heisenberg.cross_commutator
#print axioms IU16410.CentralPool.Heisenberg.guest_incidence
