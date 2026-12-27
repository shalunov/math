import IU13BWBounds
import IU13BGmFixed

/-! All equality tests on a fixed transitive set are represented by
one bounded set of triples satisfying the fixed point equation. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}

open IU13B1.Large.Emb.Eval
variable {T U Y Z : (extension A g).obj}

variable {Q : IU11121.Forcing.Order M.toSets} (C : Presentation Q) {W : Set M.obj} (w : Generic Q W)
variable {X x y p : M.obj}

theorem complete_rows (tx : M.isTrans X) :
    ∃ S, CompleteRows C X S ∧
      ∀ z, M.mem z S → ∃ r a b, M.mem r C.carrier ∧ M.mem a X ∧ M.mem b X ∧
        z = M.ordered r (M.ordered a b) := by
  obtain ⟨I,hI⟩ := M.cartesian X X
  obtain ⟨L,hL⟩ := M.cartesian C.carrier I
  have d : M.D (fun s => ∃ p x y u, s 0 = M.ordered p u ∧ u = M.ordered x y ∧
      Bisim M (s 1) p x y) := by
    apply ZFCModel.D.some
    apply ZFCModel.D.some
    apply ZFCModel.D.some
    apply ZFCModel.D.some
    exact (ZFCModel.D.orderedEq M 4 3 0).both ((ZFCModel.D.orderedEq M 0 2 1).both
      (dBisim M 5 3 2 1))
  obtain ⟨S,q⟩ := M.cut L (M.env C.edges) _ d
  change ∀ z, M.mem z S ↔ M.mem z L ∧ ∃ p x y u, z = M.ordered p u ∧ u = M.ordered x y ∧
    Bisim M C.edges p x y at q
  have row {r a b} (v : Q.valid r) (ma : M.mem a X) (mb : M.mem b X) :
      M.atPair S r (M.ordered a b) ↔ Bisim M C.edges r a b := by
    constructor
    · intro e
      obtain ⟨_,k,u,w,_,z,rfl,h⟩ := (q _).mp e
      obtain ⟨rfl,l⟩ := ordered_inj (M := M) z
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) l
      exact h
    · intro h
      exact (q _).mpr ⟨(hL _).mpr ⟨_,_,(C.valid _).mpr v,
        (hI _).mpr ⟨_,_,ma,mb,rfl⟩,rfl⟩,_,_,_,_,rfl,rfl,h⟩
  have step {r a b} (ma : M.mem a X) (mb : M.mem b X) :
      Step M C.edges S r a b ↔ Forward Q (Bisim M C.edges) r a b :=
    child_step_iff C fun _ _ l k _ v => row v (l.inside tx ma) (k.inside tx mb)
  refine ⟨S,?_,?_⟩
  · intro p x y v a b
    rw [step a b,step b a,row v a b]
    exact ⟨bisim_step C v,fun h => close C v h.1 h.2⟩
  · intro z h
    obtain ⟨p,u,hp,hu,rfl⟩ := (hL _).mp ((q z).mp h).1
    obtain ⟨a,b,ha,hb,rfl⟩ := (hI _).mp hu
    exact ⟨_,_,_,hp,ha,hb,rfl⟩

end IU13B1.SmallNames
