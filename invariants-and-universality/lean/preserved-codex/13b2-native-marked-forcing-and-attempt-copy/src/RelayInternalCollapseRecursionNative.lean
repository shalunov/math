import RelaySeedIntrinsicWFNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

def CollapseCode (V : ZFCModel.{0}) (U μ D W G : V.obj) :=
  V.sub D U ∧ LevyGraph V G D W ∧
  (∀ x y, V.mem x D → V.mem y U → V.atPair μ y x → V.mem y D) ∧
  ∀ x a, V.atPair G x a → ∀ b, V.mem b a ↔
    ∃ y, V.mem y D ∧ V.atPair μ y x ∧ V.atPair G y b

def CollapseValue (V : ZFCModel.{0}) (U μ x a : V.obj) :=
  ∃ D W G, CollapseCode V U μ D W G ∧ V.atPair G x a

theorem collapse_value_unique {U μ x a b : V.obj} (wf : InternallyWellFounded V U μ)
    (l : CollapseValue V U μ x a) (r : CollapseValue V U μ x b) : a = b := by
  obtain ⟨D,W,G,cl,gg⟩ := l
  obtain ⟨E,Z,J,cr,jj⟩ := r
  obtain ⟨S,s⟩ := V.cut U (push G (V.env J))
    (fun q => ∃ a b, V.atPair (q 1) (q 0) a ∧ V.atPair (q 2) (q 0) b ∧ a ≠ b) (by sets16410)
  change ∀ x, V.mem x S ↔ V.mem x U ∧
    ∃ a b, V.atPair G x a ∧ V.atPair J x b ∧ a ≠ b at s
  by_contra ne
  have xU := cl.1 _ (pair_domain cl.2.1.map gg).1
  obtain ⟨z,zz,min⟩ := wf S (fun x h => ((s _).mp h).1) ⟨_,(s _).mpr ⟨xU,_,_,gg,jj,ne⟩⟩
  obtain ⟨_,c,d,gz,jz,cd⟩ := (s _).mp zz
  have zD := (pair_domain cl.2.1.map gz).1
  have zE := (pair_domain cr.2.1.map jz).1
  apply cd
  apply V.laws.ext
  intro w
  constructor
  · intro wc
    obtain ⟨y,yD,yz,gy⟩ := (cl.2.2.2 _ _ gz _).mp wc
    have yU := cl.1 _ yD
    have yE := cr.2.2.1 _ _ zE yU yz
    have jy := (cr.2.1.map.2 _ yE).2
    have e : w = V.app J y := by
      by_contra n
      exact min _ ((s _).mpr ⟨yU,_,_,gy,jy,n⟩) yz
    exact (cr.2.2.2 _ _ jz _).mpr ⟨y,yE,yz,e.symm ▸ jy⟩
  · intro wd
    obtain ⟨y,yE,yz,jy⟩ := (cr.2.2.2 _ _ jz _).mp wd
    have yU := cr.1 _ yE
    have yD := cl.2.2.1 _ _ zD yU yz
    have gy := (cl.2.1.map.2 _ yD).2
    have e : V.app G y = w := by
      by_contra n
      exact min _ ((s _).mpr ⟨yU,_,_,gy,jy,n⟩) yz
    exact (cl.2.2.2 _ _ gz _).mpr ⟨y,yD,yz,e ▸ gy⟩

theorem collapse_value_downward {U μ x a y : V.obj} (l : CollapseValue V U μ x a)
    (yu : V.mem y U) (yx : V.atPair μ y x) : ∃ b, CollapseValue V U μ y b := by
  obtain ⟨D,W,G,cl,gg⟩ := l
  have yd := cl.2.2.1 _ _ (pair_domain cl.2.1.map gg).1 yu yx
  exact ⟨_,D,W,G,cl,(cl.2.1.map.2 _ yd).2⟩

theorem collapse_value_equation {U μ x a : V.obj} (wf : InternallyWellFounded V U μ)
    (l : CollapseValue V U μ x a) :
    ∀ b, V.mem b a ↔ ∃ y, V.mem y U ∧ V.atPair μ y x ∧ CollapseValue V U μ y b := by
  obtain ⟨D,W,G,cl,gg⟩ := l
  intro b
  constructor
  · intro r
    obtain ⟨y,yd,yx,gy⟩ := (cl.2.2.2 _ _ gg _).mp r
    exact ⟨y,cl.1 _ yd,yx,D,W,G,cl,gy⟩
  · rintro ⟨y,yu,yx,by'⟩
    have yd := cl.2.2.1 _ _ (pair_domain cl.2.1.map gg).1 yu yx
    have gy := (cl.2.1.map.2 _ yd).2
    have e := collapse_value_unique wf by' ⟨D,W,G,cl,gy⟩
    exact (cl.2.2.2 _ _ gg _).mpr ⟨y,yd,yx,e.symm ▸ gy⟩

/-- The exact local recursive graphs are first-order statements of the
original model. The cut and Replacement can thus collect their unique
true values without invoking external well-founded recursion. -/
theorem collapse_values_global {U μ : V.obj} (wf : InternallyWellFounded V U μ) :
    ∃ K T G, (∀ x, V.mem x K ↔ ∃ a, CollapseValue V U μ x a) ∧
      (∀ a, V.mem a T ↔ ∃ x, V.mem x K ∧ CollapseValue V U μ x a) ∧
      CollapseCode V U μ K T G ∧
      ∀ x a, V.mem x K → V.mem a T →
        (V.atPair G x a ↔ CollapseValue V U μ x a) := by
  obtain ⟨K,k⟩ := V.cut U (push U (V.env μ))
    (fun s => ∃ a, CollapseValue V (s 1) (s 2) (s 0) a)
    (by unfold CollapseValue CollapseCode LevyGraph; sets16410)
  change ∀ x, V.mem x K ↔ V.mem x U ∧ ∃ a, CollapseValue V U μ x a at k
  have kin x : V.mem x K ↔ ∃ a, CollapseValue V U μ x a := by
    refine (k _).trans ⟨And.right,?_⟩
    rintro ⟨a,D,W,G,c,g⟩
    exact ⟨c.1 _ (pair_domain c.2.1.map g).1, a,D,W,G,c,g⟩
  have form : V.D (fun s => CollapseValue V (s 2) (s 3) (s 1) (s 0)) := by
    unfold CollapseValue CollapseCode LevyGraph
    sets16410
  obtain ⟨φ,sem⟩ := form
  let p := push U (V.env μ)
  have read x a : φ.holds V.mem (push a (push x p)) ↔ CollapseValue V U μ x a := sem _
  obtain ⟨T,t⟩ := V.laws.replacement φ p K (by
    intro x xk
    obtain ⟨a,r⟩ := (kin _).mp xk
    exact ⟨a,(read _ _).mpr r,fun b br => collapse_value_unique wf ((read _ _).mp br) r⟩)
  have t' a : V.mem a T ↔ ∃ x, V.mem x K ∧ CollapseValue V U μ x a := by
    exact (t _).trans (exists_congr fun x => and_congr_right fun _ => read x a)
  obtain ⟨G,g⟩ := V.relate K T (push U (V.env μ))
    (fun s => CollapseValue V (s 2) (s 3) (s 0) (s 1))
    (by unfold CollapseValue CollapseCode LevyGraph; sets16410)
  change V.Rel K T G (CollapseValue V U μ) at g
  obtain ⟨gm,gv⟩ := g.map (by
    intro x xk
    obtain ⟨a,r⟩ := (kin _).mp xk
    exact ⟨a,(t' _).mpr ⟨x,xk,r⟩,r,fun _ _ b => collapse_value_unique wf b r⟩)
  have down x y (xk : V.mem x K) (yu : V.mem y U) (yx : V.atPair μ y x) :
      V.mem y K := (kin _).mpr (collapse_value_downward (gv _ xk) yu yx)
  refine ⟨K,T,G,kin,t',⟨fun x xk => ((k _).mp xk).1,LevyGraph.of_map gm,down,?_⟩,g.2⟩
  intro x a ga b
  obtain ⟨xk,at'⟩ := pair_domain gm ga
  have va := (g.2 _ _ xk at').mp ga
  refine (collapse_value_equation wf va _).trans ⟨?_,?_⟩
  · rintro ⟨y,yu,yx,vb⟩
    have yk := (kin _).mpr ⟨b,vb⟩
    exact ⟨y,yk,yx,(g.2 _ _ yk ((t' _).mpr ⟨y,yk,vb⟩)).mpr vb⟩
  · rintro ⟨y,yk,yx,gb⟩
    exact ⟨y,((k _).mp yk).1,yx,(g.2 _ _ yk (pair_domain gm gb).2).mp gb⟩

end IU13B2.Dyadic.InternalTree.Loom
