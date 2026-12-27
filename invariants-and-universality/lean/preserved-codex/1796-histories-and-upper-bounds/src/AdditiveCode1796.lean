import LinearSubspace1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G : GroupCode M) {Q R f d x y z t σ : M.obj}

def InBall (M : ZFCModel.{0}) (m i d x y r : M.obj) :=
  ∃ a b u, M.atPair i x a ∧ Ground.Mult M m a y b ∧ M.atPair d b u ∧ M.mem r u

def NormOpens (M : ZFCModel.{0}) (Q A m i d t : M.obj) :=
  ∀ U, M.mem U t ↔ M.sub U A ∧ ∀ x, M.mem x U → ∃ r, M.mem r Q ∧
    ∀ y, M.mem y A → InBall M m i d x y r → M.mem y U

def AdditiveCode (M : ZFCModel.{0}) (Q z w : M.obj) :=
  ∃ A m e i p σ d t, Components M z A m e i p ∧ p = M.ordered σ d ∧
    Components M w A m e i t ∧ NormOpens M Q A m i d t

theorem dAdditive (M : ZFCModel.{0}) (Q z w : Nat) :
    M.D (fun s => AdditiveCode M (s Q) (s z) (s w)) := by
  unfold AdditiveCode Components NormOpens InBall Ground.Mult
  sets16410

theorem in_ball (n : CutNorm G Q R f d) (hx : M.mem x G.carrier)
    (hy : M.mem y G.carrier) (r : M.obj) :
    InBall M G.mul G.inv d x y r ↔ M.mem r (M.app d (difference G x y)) := by
  constructor
  · rintro ⟨a,b,u,v,m,h,k⟩
    obtain rfl := (show G.inverse x = a from map_at G.unary v)
    obtain rfl := (mult_iff G (inverse_mem G hx) hy).mp m
    rw [← map_at n.norm h] at k
    exact k
  intro h
  exact ⟨_,_,_,(G.unary.2 _ hx).2, (mult_iff G (inverse_mem G hx) hy).mpr rfl,
    (n.norm.2 _ (delta_mem G hx hy)).2,h⟩

theorem norm_opens (n : CutNorm G Q R f d) :
    NormOpens M Q G.carrier G.mul G.inv d t ↔ NormTopology G d t := by
  have eq (U) :
      (M.sub U G.carrier ∧ ∀ x, M.mem x U → ∃ r, M.mem r Q ∧
        ∀ y, M.mem y G.carrier → InBall M G.mul G.inv d x y r → M.mem y U) ↔
          NormOpen G d U := by
    constructor
    · rintro ⟨u,b⟩
      refine ⟨u,fun x hx => ?_⟩
      obtain ⟨r,k,h⟩ := b x hx
      obtain ⟨a,rfl⟩ := (n.add.1 _).mp k
      exact ⟨a,fun y hy g => h _ hy ((in_ball G n (u _ hx) hy _).mpr g)⟩
    rintro ⟨u,b⟩
    refine ⟨u,fun x hx => ?_⟩
    obtain ⟨a,h⟩ := b _ hx
    exact ⟨_,n.add.1.has a,fun y hy g => h _ hy ((in_ball G n (u _ hx) hy _).mp g)⟩
  exact ⟨fun h U => (h U).trans (eq U),fun h U => (h U).trans (eq U).symm⟩

theorem additive_code (n : CutNorm G Q R f d) (w : NormTopology G d t) :
    AdditiveCode M Q (recordAt G σ d) z ↔ z = diagram G t := by
  constructor
  · rintro ⟨A,m,e,i,p,a,b,v,c,l,k,j⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_inj (components_iff.mp c)
    obtain ⟨rfl,rfl⟩ := ordered_inj l
    rw [norm_unique G w ((norm_opens G n).mp j)]
    exact components_iff.mp k
  rintro rfl
  exact ⟨_,_,_,_,_,σ,d,t,components_iff.mpr rfl,rfl,
    components_iff.mpr rfl,(norm_opens G n).mpr w⟩

end IU1796.History
