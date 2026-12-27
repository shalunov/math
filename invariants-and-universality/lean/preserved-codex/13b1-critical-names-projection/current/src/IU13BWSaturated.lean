import IU13BWSatRead
import IU13BGmSaturate

/-! Every extension subset of a covered level has a ground name
closed under equality on the whole name domain. -/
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

def Stable {M : ZFCModel.{0}} {Q : IU11121.Forcing.Order M.toSets}
    (C : Presentation Q) (X B : M.obj) :=
  Rows M X C.carrier B ∧ ∀ S, CompleteRows C X S →
    (∀ z, M.mem z S → ∃ p x y, M.mem p C.carrier ∧ M.mem x X ∧ M.mem y X ∧
      z = M.ordered p (M.ordered x y)) → Saturated M C.edges S B

theorem Stable.keys (a : Stable C X B) : Keys M B X := by
  intro x p k
  obtain ⟨u,_,m,_,e⟩ := a.1 _ k
  exact (ordered_inj (M := M) e).1.symm ▸ m

include w in
theorem stable_name (tf : Same A g W T) (tx : M.isTrans X)
    (c : Covers (extension A g) T (check A g X) Y)
    (v : Value (extension A g) T (check A g L) Y) :
    ∃ B, Stable C X B ∧ Value (extension A g) T (check A g B) Y ∧
    ∀ x, M.mem x X → ((∃ y, (extension A g).mem y Y ∧
      Value (extension A g) T (check A g x) y) ↔ Read A g T B x) := by
  let E := extension A g
  let i := base A g
  obtain ⟨B,rows,z,sat⟩ := saturation C w tx L
  have st : Stable C X B := ⟨rows,sat⟩
  have ev (x) (hx : M.mem x X) y (p : Value E T (i.j x) y) :
      E.mem y Y ↔ Read A g T B x := by
    obtain ⟨D,t,m,n⟩ := two_in (V := M) (a := x) (b := L)
    exact (quotient_member A g C w tf t m n p v).symm.trans
      ((z x hx).trans (visible A g tf B x).symm)
  obtain ⟨D,t,m,_⟩ := two_in (V := M) (a := B) (b := B)
  obtain ⟨Z,r⟩ := total (trans_image i t) T ((i.mem _ _).mpr m)
  have eq : Z = Y := by
    apply E.laws.ext
    intro y
    constructor
    · intro hy
      obtain ⟨u,⟨a,ma,k⟩,p⟩ := r.children.2 _ hy
      obtain ⟨x,q,e,rfl,_⟩ := Emb.Eval.old_edge i k
      exact (ev x (st.keys C x q e) y p).mpr ⟨a,ma,k⟩
    · intro hy
      obtain ⟨u,hu,p⟩ := c _ hy
      obtain ⟨x,hx,rfl⟩ := (i.members _ _).mp hu
      obtain ⟨a,k,q⟩ := r.children.1 _ ((ev x hx y p).mp hy)
      exact k.unique p ▸ q
  refine ⟨B,st,eq ▸ r,fun x hx => ?_⟩
  obtain ⟨y,l⟩ := total (trans_image i tx) T ((i.mem _ _).mpr hx)
  exact ⟨fun ⟨a,h,p⟩ => (ev _ hx a p).mp h,fun d => ⟨y,(ev _ hx y l).mpr d,l⟩⟩

end IU13B1.SmallNames
