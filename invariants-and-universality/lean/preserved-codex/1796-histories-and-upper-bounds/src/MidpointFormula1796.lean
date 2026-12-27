import NormFormula1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f d b P T U p x y z a σ : M.obj} (G : GroupCode M)

def SumFormula (M : ZFCModel.{0}) (d f P x y z : M.obj) :=
  ∃ r s u v, M.atPair d x r ∧ M.atPair d y s ∧ M.atPair P r u ∧ M.atPair P s v ∧
    Mult M f u v z

theorem dSumFormula (M : ZFCModel.{0}) (d f P x y z : Nat) :
    M.D (fun s => SumFormula M (s d) (s f) (s P) (s x) (s y) (s z)) := by
  unfold SumFormula Mult
  sets16410

theorem sum_formula (e : Exponent M Q R T U p f P) (n : CutNorm G Q R f d)
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    SumFormula M d f P x y z ↔ pSum M f P (M.app d x) (M.app d y) = z := by
  have l := n.norm.2 _ hx
  have h := n.norm.2 _ hy
  have r := e.map.2 _ l.1
  have v := e.map.2 _ h.1
  constructor
  · rintro ⟨_,_,_,_,i,j,k,w,c⟩
    obtain rfl := map_at n.norm i
    obtain rfl := map_at n.norm j
    obtain rfl := map_at e.map k
    obtain rfl := map_at e.map w
    exact (e.add.read r.1 v.1).mp c
  · exact fun k => ⟨_,_,_,_,l.2,h.2,r.2,v.2,(e.add.read r.1 v.1).mpr k⟩

def MidFormula (M : ZFCModel.{0}) (A m i d σ f P a : M.obj) :=
  ∀ x y, M.mem x A → M.mem y A →
    ∃ v r s u w b c t, M.atPair i y v ∧ Mult M m x y r ∧ Mult M m x v s ∧
      Mult M σ a r u ∧ Mult M σ a s w ∧ SumFormula M d f P x y b ∧
      SumFormula M d f P u w c ∧ Mult M f c c t ∧ M.sub b t

theorem dMidFormula (M : ZFCModel.{0}) (A m i d σ f P a : Nat) :
    M.D (fun s => MidFormula M (s A) (s m) (s i) (s d) (s σ) (s f) (s P) (s a)) := by
  unfold MidFormula Mult
  repeat first | apply dSumFormula | apply D.atom | apply D.atPair | apply D.orderedEq |
    apply D.sub | apply D.both | apply D.imp | apply D.some | apply D.every

theorem mid_formula (e : Exponent M Q R T U p f P) (n : CutNorm G Q R f d)
    (k : Action G R σ) (ha : M.mem a R) :
    MidFormula M G.carrier G.mul G.inv d σ f P a ↔ MidpointLaw G d f P σ a := by
  have law (x y) (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :=
    e.sum_mem (n.norm.2 _ hx).1 (n.norm.2 _ hy).1
  constructor
  · intro h x y hx hy
    obtain ⟨v,r,s,u,w,b,c,t,j,l,g,v1,v2,z,z',m,p'⟩ := h _ _ hx hy
    obtain rfl := (show G.inverse y = v from map_at G.unary j)
    have i := inverse_mem G hy
    obtain rfl := (mult_iff G hx hy).mp l
    obtain rfl := (mult_iff G hx i).mp g
    obtain rfl := (k.read G ha (product_mem G hx hy)).mp v1
    obtain rfl := (k.read G ha (product_mem G hx i)).mp v2
    have h1 := k.mem G ha (product_mem G hx hy)
    have h2 := k.mem G ha (product_mem G hx i)
    obtain rfl := (sum_formula G e n hx hy).mp z
    obtain rfl := (sum_formula G e n h1 h2).mp z'
    have o := law _ _ h1 h2
    obtain rfl := (e.add.read o o).mp m
    exact p'
  · intro h x y hx hy
    have i := inverse_mem G hy
    have h1 := k.mem G ha (product_mem G hx hy)
    have h2 := k.mem G ha (product_mem G hx i)
    have o := law _ _ h1 h2
    exact ⟨_,_,_,_,_,_,_,_,(G.unary.2 _ hy).2,(mult_iff G hx hy).mpr rfl,
      (mult_iff G hx i).mpr rfl,(k.read G ha (product_mem G hx hy)).mpr rfl,
      (k.read G ha (product_mem G hx i)).mpr rfl,(sum_formula G e n hx hy).mpr rfl,
      (sum_formula G e n h1 h2).mpr rfl,(e.add.read o o).mpr rfl,h _ _ hx hy⟩

end IU1796.History
