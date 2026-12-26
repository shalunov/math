import IU611Sharpness

/-! Recursion along internal well-orders whose strict initial segments
inject into ω. A partial rank is a graph on a downward-closed set. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u
variable {M : Sets.{u}} [z : ZF M]

local infixl:80 " ◃ " => get M
open F T
variable {B f x y : M.obj}
variable {a r d g t e i j : M.obj}

def Down (M : Sets.{u}) (a r d : M.obj) :=
  M.sub d a ∧ ∀ i, M.mem i d → ∀ j, M.mem j a → M.atPair r j i → M.mem j d

def Ranked (M : Sets.{u}) (a r f : M.obj) :=
  M.Map f a M.omegaOne ∧ ∀ i, M.mem i a → ∀ t, M.mem t (get M f i) ↔
    ∃ j, M.mem j a ∧ M.atPair r j i ∧ get M f j = t

def Image (M : Sets.{u}) (f d t : M.obj) :=
  ∀ x, M.mem x t ↔ ∃ j, M.mem j d ∧ get M f j = x

def Segment (M : Sets.{u}) (a r i d : M.obj) :=
  ∀ x, M.mem x d ↔ M.mem x a ∧ M.atPair r x i

def Possible (M : Sets.{u}) (a r x t : M.obj) :=
  ∃ d f, Down M a r d ∧ Ranked M d r f ∧ M.mem x d ∧ get M f x = t

namespace F
def down (a r d : Nat) := conj (sub d a) (.all (.imp (.mem 0 (d+1))
  (.all (.imp (.mem 0 (a+2)) (.imp (edge (r+2) 0 1) (.mem 0 (d+2)))))))

def ranked (a r f w : Nat) := conj (func f a w)
  (.all (.imp (.mem 0 (a+1)) (.all (iffP (T.mem 0 (.app (.var (f+2)) 1))
    (ex (conj (.mem 0 (a+3)) (conj (edge (r+3) 0 2)
      (T.eq (.app (.var (f+3)) 0) 1))))))))

def image (f d t : Nat) := Formula.all (iffP (.mem 0 (t+1)) (ex
  (conj (.mem 0 (d+2)) (T.eq (.app (.var (f+2)) 0) 1))))

@[simp] theorem downH {s : Nat → M.obj} {u v w : Nat} :
    Formula.holds M.mem s (down u v w) ↔ Down M (s u) (s v) (s w) := by
  simp [down,Down,push]

@[simp] theorem imageH {s : Nat → M.obj} {u v w : Nat} :
    Formula.holds M.mem s (image u v w) ↔ Image M (s u) (s v) (s w) := by
  simp [image,Image,push,eval]
end F

theorem possibleDef (a r : M.obj) : DefRel M (Possible M a r) := by
  refine ⟨ex (ex (conj (down 4 5 1) (conj (ranked 1 5 0 6)
    (conj (.mem 3 1) (T.eq (.app 0 3) 2))))),push a (push r (env M.omegaOne)),
    fun x t => ?_⟩
  simp [ranked,Possible,Ranked,push,eval,env]

omit z in
theorem fullDown (a r : M.obj) : Down M a r a :=
  ⟨subRefl _,fun _ _ _ h _ => h⟩

theorem segmentExists (a r i : M.obj) : ∃ d, Segment M a r i d := by
  obtain ⟨d,hd⟩ := z.separation (edge 1 0 2) (push r (env i)) a
  exact ⟨d,fun x => by rw [hd,edgeH];rfl⟩

omit z in
theorem downSegment (hr : WellOrder M r a) (hi : M.mem i a)
    (hd : Segment M a r i d) : Down M a r d :=
  ⟨fun _ h => ((hd _).mp h).1,fun x hx y hy k =>
    (hd _).mpr ⟨hy,hr.2.2.1 y x i hy ((hd _).mp hx).1 hi k ((hd _).mp hx).2⟩⟩

theorem rankCompatible (hr : WellOrder M r a)
    (hd : Down M a r d) (he : Down M a r e)
    (hf : Ranked M d r f) (hg : Ranked M e r g) (hx : M.mem x d) (hy : M.mem x e) :
    f ◃ x = g ◃ x := by
  apply Classical.byContradiction
  intro h
  obtain ⟨b,hb⟩ := z.separation (conj (.mem 0 1) (neg (T.eq (.app 2 0) (.app 3 0))))
    (push e (push f (env g))) d
  have spec (u) : M.mem u b ↔ M.mem u d ∧ M.mem u e ∧ f ◃ u ≠ g ◃ u := by
    simp [hb,eval,push,env]
  obtain ⟨u,hu,hm⟩ := hr.2.2.2.2 b (fun _ h' => hd.1 _ ((spec _).mp h').1)
    (fun eq => z.empty_spec _ (eq ▸ (spec _).mpr ⟨hx,hy,h⟩))
  obtain ⟨ud,ue,k⟩ := (spec _).mp hu
  apply k
  apply z.ext
  intro v
  rw [hf.2 u ud,hg.2 u ue]
  apply exists_congr
  intro j
  have agree (jd : M.mem j d) (je : M.mem j e) (lt : M.atPair r j u) :
      f ◃ j = g ◃ j :=
    Classical.byContradiction (fun hn => hm j ((spec _).mpr ⟨jd,je,hn⟩) lt)
  constructor
  · rintro ⟨jd,lt,eq⟩
    have je := he.2 u ue j (hd.1 _ jd) lt
    exact ⟨je,lt,(agree jd je lt).symm.trans eq⟩
  rintro ⟨je,lt,eq⟩
  have jd := hd.2 u ud j (he.1 _ je) lt
  exact ⟨jd,lt,(agree jd je lt).trans eq⟩

theorem rankInj (hr : WellOrder M r a) (hb : Down M a r d) (hf : Ranked M d r f)
    (hx : M.mem x d) (hy : M.mem y d) (e : f ◃ x = f ◃ y) : x = y := by
  rcases hr.2.2.2.1 x y (hb.1 _ hx) (hb.1 _ hy) with k|k|k
  · exact k
  · exact (irreflexive _ ((hf.2 _ hy _).mpr ⟨x,hx,k,e⟩)).elim
  exact (irreflexive _ ((hf.2 _ hx _).mpr ⟨y,hy,k,e.symm⟩)).elim

theorem rankImage (hr : WellOrder M r a) (hb : Down M a r d) (hf : Ranked M d r f)
    (he : Down M a r e) (hsub : M.sub e d) (h : M.AtMost e M.omega) :
    ∃ t, M.mem t M.omegaOne ∧ Image M f e t := by
  obtain ⟨t,ht⟩ := z.separation (ex (conj (.mem 0 2) (T.eq (.app 3 0) 1)))
    (push e (env f)) M.omegaOne
  have spec : Image M f e t := by
    intro y
    rw [ht]
    simp only [exH,conjH,memH,T.eqH,eval,push,env]
    refine ⟨And.right,fun k => ⟨?_,k⟩⟩
    obtain ⟨i,hi,rfl⟩ := k
    exact getVal hf.1 (hsub i hi)
  have ord (i) (hi : M.mem i t) : M.Ordinal i :=
    ((z.omegaOne_spec _).mp ((ht _).mp hi).1).1
  refine ⟨t,(z.omegaOne_spec _).mpr ⟨⟨?_,fun i hi => (ord i hi).1,fun i j hi hj =>
    ordinalCompare (ord i hi) (ord j hj)⟩,?_⟩,spec⟩
  · intro y hy n hn
    obtain ⟨i,hi,rfl⟩ := (spec _).mp hy
    obtain ⟨j,hj,k,rfl⟩ := (hf.2 i (hsub _ hi) _).mp hn
    exact (spec _).mpr ⟨j,he.2 _ hi _ (hb.1 _ hj) k,rfl⟩
  obtain ⟨g,hg,hi⟩ := h
  let P := fun i y => ∃ j, M.mem j e ∧ f ◃ j = i ∧ g ◃ j = y
  have dp : DefRel M P := by
    refine ⟨ex (conj (.mem 0 3) (conj (T.eq (.app 4 0) 2) (T.eq (.app 5 0) 1))),
      push e (push f (env g)),fun i y => ?_⟩
    simp [P,eval,push,env]
  have tot (i) (hit : M.mem i t) : ∃ y, M.mem y M.omega ∧ P i y := by
    obtain ⟨j,hj,rfl⟩ := (spec _).mp hit
    exact ⟨_,getVal hg hj,j,hj,rfl,rfl⟩
  have un (i) (_ : M.mem i t) (x y) (_ : M.mem x M.omega) (_ : M.mem y M.omega)
      (k : P i x) (l : P i y) : x = y := by
    obtain ⟨j,hj,kj,rfl⟩ := k
    obtain ⟨m,hm,km,rfl⟩ := l
    rw [rankInj hr hb hf (hsub _ hj) (hsub _ hm) (kj.trans km.symm)]
  obtain ⟨v,hv,k⟩ := makeGraph dp tot un
  refine ⟨v,hv,fun i j hi' hj eq => ?_⟩
  obtain ⟨u,hu,ku,lu⟩ := k _ hi'
  obtain ⟨m,hm,km,lm⟩ := k _ hj
  rw [←ku,←km,getInj hg hi hu hm (lu.trans (eq.trans lm.symm))]

end IU611
