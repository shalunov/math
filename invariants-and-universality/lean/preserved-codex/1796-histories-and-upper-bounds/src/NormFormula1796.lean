import ScalarFormula1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f g w σ d : M.obj} (G : GroupCode M)

def NormFormula (M : ZFCModel.{0}) (Q R f g A m i v σ d : M.obj) :=
  M.Map d A R ∧ M.atPair d i Q ∧
  (∀ x, M.mem x A → M.atPair d x Q → x = i) ∧
  (∀ x, M.mem x A → ∃ a y, M.atPair d x a ∧ M.atPair v x y ∧ M.atPair d y a) ∧
  (∀ x y, M.mem x A → M.mem y A → ∃ a b c z h, Mult M m x y z ∧ Mult M m y x z ∧
    M.atPair d x a ∧ M.atPair d y b ∧ M.atPair d z c ∧ Mult M f a b h ∧ M.sub h c) ∧
  ∀ a x, M.mem a R → M.mem x A → ∃ y b c,
    Mult M σ a x y ∧ M.atPair d x b ∧ Mult M g a b c ∧ M.atPair d y c

theorem dNormFormula (M : ZFCModel.{0}) (Q R f g A m i v σ d : Nat) :
    M.D (fun s => NormFormula M (s Q) (s R) (s f) (s g) (s A) (s m) (s i) (s v)
      (s σ) (s d)) := by
  unfold NormFormula Mult
  sets16410

theorem norm_formula (c : Coefficients M Q R f g w) (s : Action G R σ)
    (l : ScalarLaws G Q R f g w σ) :
    NormFormula M Q R f g G.carrier G.mul G.id G.inv σ d ↔
      NormSpace G Q R f g w σ d ∧ Definite G Q d := by
  constructor
  · rintro ⟨m,z,de,sym,pl,sc⟩
    have add (x y) (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
        G.prod x y = G.prod y x ∧
        M.sub (joinVal M f (M.app d x) (M.app d y)) (M.app d (G.prod x y)) := by
      obtain ⟨a,b,u,v,h,p,q,k,j,o,t,r⟩ := pl _ _ hx hy
      obtain rfl := (mult_iff G hx hy).mp p
      obtain rfl := map_at m k
      obtain rfl := map_at m j
      obtain rfl := map_at m o
      obtain rfl := (c.add.read (m.2 _ hx).1 (m.2 _ hy).1).mp t
      exact ⟨((mult_iff G hy hx).mp q).symm,r⟩
    refine ⟨⟨c,fun _ _ hx hy => (add _ _ hx hy).1,
      ⟨c.line,c.add,m,map_at m z,?_,fun _ _ hx hy => (add _ _ hx hy).2⟩,s,l,?_⟩,
      fun _ hx k => de _ hx (k ▸ (m.2 _ hx).2)⟩
    · intro x hx
      obtain ⟨a,y,h,i,j⟩ := sym _ hx
      unfold GroupCode.inverse
      rw [map_at G.unary i,map_at m j,map_at m h]
    · intro a x ha hx
      obtain ⟨y,b,z,h,i,j,k⟩ := sc _ _ ha hx
      rw [(s.read G ha hx).mp h,map_at m k,map_at m i,(c.times.read ha (pair_domain m i).2).mp j]
  rintro ⟨n,y⟩
  have m := n.norm.norm
  refine ⟨m,n.norm.zero ▸ (m.2 _ G.unit_mem).2,fun _ hx k => y _ hx (map_at m k),?_,?_,?_⟩
  · intro x hx
    refine ⟨_,_,(m.2 _ hx).2,(G.unary.2 _ hx).2,?_⟩
    exact n.norm.symm _ hx ▸ (m.2 _ (inverse_mem G hx)).2
  · intro x v hx hv
    exact ⟨_,_,_,_,_,(mult_iff G hx hv).mpr rfl,(mult_iff G hv hx).mpr (n.abelian _ _ hv hx),
      (m.2 _ hx).2,(m.2 _ hv).2,(m.2 _ (product_mem G hx hv)).2,
      (c.add.read (m.2 _ hx).1 (m.2 _ hv).1).mpr rfl,n.norm.triangle _ _ hx hv⟩
  · intro a x ha hx
    exact ⟨_,_,_,(s.read G ha hx).mpr rfl,(m.2 _ hx).2,(c.times.read ha (m.2 _ hx).1).mpr rfl,
      n.homogeneous _ _ ha hx ▸ (m.2 _ (s.mem G ha hx)).2⟩

end IU1796.History
