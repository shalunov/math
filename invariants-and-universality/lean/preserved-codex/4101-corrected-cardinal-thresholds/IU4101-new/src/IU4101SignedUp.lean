import IU4101RawUp
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]
universe v
variable {U : Type v} [Membership U U] {i : U → V}

/-- Contravariance of negative as well as positive tests uses both
directions of coordinate absoluteness. Ill-formed history indices
continue to name the full space. -/
theorem boxAbs (e : Initial i) {B J z o I j x : U} {B' : V}
    (same : ∀ n, row B' (i n) (i x) ↔ row B n x) :
    Box B' (i J) (i z) (i o) (i I) (i j) (i x) ↔ Box B J z o I j x := by
  constructor
  · intro p h hj k d n s v a
    exact (same n).symm.trans ((p _ (e.valUp hj) _ _ _ _ (e.valUp v) (atUp e a)).trans
      ⟨e.one s z,congrArg i⟩)
  · intro p h hj k d n s v a
    obtain ⟨h',l,hj',rfl,q⟩ := e.back hj
    have lj := e.one _ _ q
    subst l
    obtain ⟨k',d',v',rfl,rfl⟩ := e.back v
    obtain ⟨n',s',t,a',rfl,rfl,t'⟩ := atBack e a
    have td := e.one _ _ t'
    subst t
    exact (same _).trans ((p _ hj' _ _ _ _ v' a').trans ⟨congrArg i,e.one s' z⟩)

theorem basisAbs (H : ZF V) (h : ZF U) (e : Initial i)
    {w a X B D J z o I H₀ S l u v t : U} {X' B' D' : V}
    (lft : RawOpen w a X B D J z o I)
    (rgt : RawOpen (i w) (i a) X' B' D' (i J) (i z) (i o) (i I))
    (c : HasCoords w X B H₀ S l u v t)
    (c' : HasCoords (i w) X' B' (i H₀) (i S) (i l) (i u) (i v) (i t))
    (x : U) (hx : x ∈ X) (j : U) (jw : j ∈ w) :
    row D' (i j) (i x) ↔ row D j x := by
  have hx' := (rgt.data _).mpr (dataUp e ((lft.data _).mp hx))
  exact (rgt.boxes.2 _ _ ((e.mem _ _).mpr jw) hx').trans
    ((boxAbs e (fun _ => cylinderAbs h H e c c' hx hx')).trans (lft.boxes.2 _ _ jw hx).symm)
end IU4101.Charts
