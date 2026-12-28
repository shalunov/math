import IU13BNativeOrdinalTreePrefix

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
open IU13B.ModelBT.Wadge

namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}} {F d κ α T H C x : M.obj}

def BitsAt (M : ZFCModel.{0}) (x n p : M.obj) :=
  M.sub p n ∧ ∀ i, M.mem i n → (M.mem i p ↔ M.mem i x)

private theorem bitsAt_unique {x n p q : M.obj}
    (hp : BitsAt M x n p) (hq : BitsAt M x n q) : p = q := by
  apply M.laws.ext
  intro i
  refine ⟨fun h => (hq.2 _ (hp.1 _ h)).mpr ((hp.2 _ (hp.1 _ h)).mp h),?_⟩
  intro h
  exact (hp.2 _ (hq.1 _ h)).mpr ((hq.2 _ (hq.1 _ h)).mp h)

def TraceSection (M : ZFCModel.{0}) (α H x s : M.obj) :=
  M.Map s M.omega α ∧ ∀ n, M.mem n M.omega →
    ∃ p q, BitsAt M x n p ∧ M.Map q n α ∧ M.sub q s ∧
      M.mem (M.ordered n (M.ordered p q)) H

def CorrespondingProduct (M : ZFCModel.{0}) (T H C : M.obj) :=
  ∀ v, M.mem v C ↔ ∃ n p g q, v = M.ordered (M.ordered n (M.ordered p g))
      (M.ordered n (M.ordered p q)) ∧
    M.mem (M.ordered n (M.ordered p g)) T ∧ M.mem (M.ordered n (M.ordered p q)) H

theorem exists_correspondingProduct (M : ZFCModel.{0}) (T H : M.obj) :
    ∃ C, CorrespondingProduct M T H C := by
  obtain ⟨U,u⟩ := M.cartesian T H
  obtain ⟨C,c⟩ := M.cut U (push T (M.env H))
    (fun e => ∃ n p g q s t x y, x = M.ordered p g ∧ y = M.ordered p q ∧
      s = M.ordered n x ∧ t = M.ordered n y ∧ e 0 = M.ordered s t ∧
      M.mem s (e 1) ∧ M.mem t (e 2)) (by sets16410)
  refine ⟨C,fun v => (c v).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,n,p,g,q,s,t,x,y,rfl,rfl,rfl,rfl,e,hs,ht⟩
    exact ⟨n,p,g,q,e,hs,ht⟩
  · rintro ⟨n,p,g,q,rfl,hs,ht⟩
    exact ⟨(u _).mpr ⟨_,_,hs,ht,rfl⟩,n,p,g,q,_,_,_,_,rfl,rfl,rfl,rfl,rfl,hs,ht⟩

def JointProjection (M : ZFCModel.{0}) (κ α C x s f : M.obj) :=
  M.Map f M.omega κ ∧ M.Map s M.omega α ∧ ∀ n, M.mem n M.omega →
    ∃ p g q, BitsAt M x n p ∧ M.Map q n α ∧ M.sub g f ∧ M.sub q s ∧
      M.mem (M.ordered (M.ordered n (M.ordered p g)) (M.ordered n (M.ordered p q))) C

private theorem correspondingProduct_at (c : CorrespondingProduct M T H C)
    (n p g q : M.obj) :
    M.mem (M.ordered (M.ordered n (M.ordered p g)) (M.ordered n (M.ordered p q))) C ↔
      M.mem (M.ordered n (M.ordered p g)) T ∧ M.mem (M.ordered n (M.ordered p q)) H := by
  refine (c _).trans ⟨?_,fun h => ⟨n,p,g,q,rfl,h⟩⟩
  rintro ⟨j,u,a,b,e,ht,hh⟩
  obtain ⟨t₁,t₂⟩ := ordered_inj (M := M) e
  exact ⟨t₁.symm ▸ ht,t₂.symm ▸ hh⟩

theorem jointProjection_iff (j : CorrespondingProduct M T H C) {s : M.obj} :
    (∃ f, JointProjection M κ α C x s f) ↔
      ProjectionAt M κ T x ∧ TraceSection M α H x s := by
  constructor
  · rintro ⟨f,fm,sm,h⟩
    constructor
    · refine ⟨f,fm,?_⟩
      intro n hn
      obtain ⟨p,g,q,bits,_,gs,_,c⟩ := h _ hn
      exact ⟨p,g,bits.1,bits.2,gs,((correspondingProduct_at j _ _ _ _).mp c).1⟩
    · refine ⟨sm,?_⟩
      intro n hn
      obtain ⟨p,g,q,bits,qm,_,qs,c⟩ := h _ hn
      exact ⟨p,q,bits,qm,qs,((correspondingProduct_at j _ _ _ _).mp c).2⟩
  · rintro ⟨⟨f,fm,rank⟩,sm,trace⟩
    refine ⟨f,fm,sm,?_⟩
    intro n hn
    obtain ⟨p,g,ps,bits,gs,a⟩ := rank _ hn
    obtain ⟨p',q,bits',qm,qs,b⟩ := trace _ hn
    rw [←bitsAt_unique ⟨ps,bits⟩ bits'] at b
    exact ⟨p,g,q,⟨ps,bits⟩,qm,gs,qs,(correspondingProduct_at j _ _ _ _).mpr ⟨a,b⟩⟩

/-- Exact projection on a specified common trace: the rank witness exists
exactly when the traced bad-section tree is well-founded. -/
theorem joint_wf_projection {W s : M.obj} (j : CorrespondingProduct M T H C)
    (ht : RankedTree M F d M.omegaOne T) (w : words M F)
    (dmap : M.Map d F M.omega) (dinj : M.InjOn d F) (donto : M.Onto d F M.omega)
    (wf : WF M F d W) (hx : real M x) :
    (∃ f, JointProjection M M.omegaOne α C x s f) ↔
      M.mem x W ∧ TraceSection M α H x s := by
  rw [jointProjection_iff j,←tree_wf_projection w dmap dinj donto wf ht hx]

end IU13B1.NativeProjection
