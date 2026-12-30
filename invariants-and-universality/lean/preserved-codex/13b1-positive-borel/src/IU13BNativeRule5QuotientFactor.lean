import IU13BNativeRule5QuotientTuple

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- Both Tarski–Vaught inputs of actual_factor_elementary for the
literal unary range Z. Every internal arity is allowed. The selected
witness is evaluated at the very same ordinal as the packed tuple. -/
theorem QuotientValues.factor_inputs {δ H Ambient X Y j τ α E P Z c : V.obj}
    (qv : QuotientValues V Ambient τ α (V.app H (V.succ α)) E j P Z c)
    (d : Inaccessible V δ) (h : levels V δ H) (incl : V.sub (V.app H δ) Ambient)
    (k : Inaccessible V τ) (ta : V.mem τ α) (ad : V.mem α δ) (ha : Inaccessible V α)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X) (load : V.sub (V.app H α) Y) (jump : V.mem α (V.app j τ))
    (seed : ∀ D a, V.sub D τ → V.mem a α →
      (Scope.SeedMember V Ambient V.empty V.one E D a ↔ V.mem a (V.app j D)))
    (fix : ∀ b, V.mem b τ → V.app j b = b) :
    (∀ n s, V.mem n V.omega → V.Map s n Z → V.mem s Y) ∧
    (∀ n s R a, V.mem n V.omega → V.Map s n Z → V.mem R X →
      (∀ x y, V.atPair R x y → V.mem y (V.app H (V.succ α))) → V.mem a Y →
      V.atPair (V.app j R) s a → ∃ y, V.mem y Z ∧ V.atPair (V.app j R) s y) := by
  constructor
  · intro n s nw sm
    obtain ⟨_,_,_,_,_,_,_,sy,_⟩ := qv.packed_tuple d h k ta ad ha e tx ty inc load jump fix nw sm
    exact sy
  · intro n s R u nw sm rx bound uy su
    obtain ⟨a,Q,T,aa,ak,qm,qx,sy,qs⟩ := qv.packed_tuple d h k ta ad ha e tx ty inc load jump fix nw sm
    have td := d.1.1.1 _ ad _ ta
    have kr := h.ordinals d.1.1 (at_top _ _) _ td
    have ar := (quotient_successor d h ad Ambient).1
    have non := h.ordinals d.1.1 (below_top (inaccessible_succ_mem d ad)) _ (at_top _ _)
    obtain ⟨f,y,fm,fx,_,fy,hit⟩ := Labels.packed_relation_witness_on_same_seed e tx ty
      (inc _ kr) (inc _ ar) qx rx qm bound
      (fun _ m => inc _ (rank_map_mem d h kr ar m)) non ak sy uy qs su
    have same : V.sub τ τ := fun _ h => h
    have fr := rank_map_mem d h kr ar fm
    have pp := (qv.stock (V.ordered f a)).mpr
      ⟨_,incl _ fr,_,aa,_,incl _ kr,same,fm,(seed _ _ same aa).mpr ak,rfl⟩
    have py := (qv.graph _ pp _).mpr ⟨_,_,_,rfl,(e.1.2 _ fx).2,fy⟩
    exact ⟨_,(pair_domain qv.map py).2,hit⟩

end IU13B1.RankClock.Rule5
