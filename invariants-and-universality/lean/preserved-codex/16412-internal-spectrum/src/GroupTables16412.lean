import RowDiagonal16412

/-! A pure membership test for valid tables on a prescribed carrier.
Both operations and the unit are part of the code. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {m k D x y z : M.obj}

def MulAt (N : ZFCModel.{u}) (m x y z : N.obj) : Prop :=
  ∃ p, p = N.ordered x y ∧ N.atPair m p z

theorem dMul (N : ZFCModel.{u}) (a b c d : Nat) :
    N.D (fun s => MulAt N (s a) (s b) (s c) (s d)) := by
  unfold MulAt
  sets16410

theorem at_mul (h : MulAt M m x y z) : M.atPair m (M.ordered x y) z := by
  obtain ⟨_,rfl,h⟩ := h
  exact h

theorem value_mul (hm : M.Map m D k) (h : MulAt M m x y z) :
    M.productAt m x y = z := map_at hm (at_mul h)

theorem evaluate_mul (hd : M.Product k k D) (hm : M.Map m D k)
    (hx : M.mem x k) (hy : M.mem y k) :
    M.mem (M.productAt m x y) k ∧ MulAt M m x y (M.productAt m x y) := by
  have h := hm.2 _ ((hd _).mpr ⟨x,y,hx,hy,rfl⟩)
  exact ⟨h.1,_,rfl,h.2⟩

theorem prod_mem (G : GroupCode M) {x y} (hx : M.mem x G.carrier)
    (hy : M.mem y G.carrier) : M.mem (G.prod x y) G.carrier := by
  obtain ⟨_,hd,hm⟩ := G.binary
  exact (evaluate_mul (M := M) hd hm hx hy).1

theorem prod_graph (G : GroupCode M) {x y} (hx : M.mem x G.carrier)
    (hy : M.mem y G.carrier) : MulAt M G.mul x y (G.prod x y) := by
  obtain ⟨_,hd,hm⟩ := G.binary
  exact (evaluate_mul (M := M) hd hm hx hy).2

theorem prod_unique (G : GroupCode M) {x y z} (h : MulAt M G.mul x y z) :
    G.prod x y = z := by
  obtain ⟨_,_,hm⟩ := G.binary
  exact value_mul (M := M) hm h

def Table (N : ZFCModel.{u}) (k m e v : N.obj) : Prop :=
  N.mem e k ∧ (∃ d, N.Product k k d ∧ N.Map m d k) ∧ N.Map v k k ∧
  (∀ x y z, N.mem x k → N.mem y k → N.mem z k →
    ∃ a b c, MulAt N m x y a ∧ MulAt N m y z b ∧ MulAt N m a z c ∧ MulAt N m x b c) ∧
  ∀ x, N.mem x k →
    MulAt N m e x x ∧ MulAt N m x e x ∧
      ∃ y, N.atPair v x y ∧ MulAt N m y x e ∧ MulAt N m x y e

theorem dTable (N : ZFCModel.{u}) (k m e v : Nat) :
    N.D (fun s => Table N (s k) (s m) (s e) (s v)) := by
  unfold Table
  repeat' first | apply dMul | apply D.product | apply D.graph | apply D.atom | apply D.atPair | apply D.both | apply D.imp | apply D.some | apply D.every

theorem table_of_group (G : GroupCode M) : Table M G.carrier G.mul G.id G.inv := by
  refine ⟨G.unit_mem,G.binary,G.unary,?_,?_⟩
  · intro a b c ha hb hc
    refine ⟨_,_,_,prod_graph G ha hb,prod_graph G hb hc,prod_graph G (prod_mem G ha hb) hc,?_⟩
    change MulAt M _ _ _ (M.productAt G.mul (M.productAt G.mul a b) c)
    rw [G.assoc a b c ha hb hc]
    exact prod_graph G ha (prod_mem G hb hc)
  · intro a ha
    have hinv := (G.unary.2 _ ha).1
    obtain ⟨l,r⟩ := G.unit_law a ha
    obtain ⟨u,v⟩ := G.inv_law a ha
    exact ⟨Eq.mp (congrArg (MulAt M G.mul G.id a) l) (prod_graph G G.unit_mem ha),
      Eq.mp (congrArg (MulAt M G.mul a G.id) r) (prod_graph G ha G.unit_mem),
      _,(G.unary.2 _ ha).2,
      Eq.mp (congrArg (MulAt M G.mul (M.app G.inv a) a) u) (prod_graph G hinv ha),
      Eq.mp (congrArg (MulAt M G.mul a (M.app G.inv a)) v) (prod_graph G ha hinv)⟩

def groupOfTable {e v : M.obj} (h : Table M k m e v) : GroupCode M where
  carrier := k
  mul := m
  id := e
  inv := v
  unit_mem := h.1
  binary := h.2.1
  unary := h.2.2.1
  assoc := by
    intro a b c ha hb hc
    obtain ⟨x,y,z,p,q,r,t⟩ := h.2.2.2.1 a b c ha hb hc
    obtain ⟨_,_,hm⟩ := h.2.1
    rw [value_mul (M := M) hm p,value_mul (M := M) hm q,
      value_mul (M := M) hm r,value_mul (M := M) hm t]
  unit_law := by
    intro a ha
    obtain ⟨p,q,_⟩ := h.2.2.2.2 _ ha
    obtain ⟨_,_,hm⟩ := h.2.1
    exact ⟨value_mul (M := M) hm p,value_mul (M := M) hm q⟩
  inv_law := by
    intro a ha
    obtain ⟨_,_,y,hy,p,q⟩ := h.2.2.2.2 _ ha
    obtain ⟨_,_,hm⟩ := h.2.1
    rw [map_at h.2.2.1 hy]
    exact ⟨value_mul (M := M) hm p,value_mul (M := M) hm q⟩

def Valid (N : ZFCModel.{u}) (k z : N.obj) : Prop :=
  ∃ m e v p q, Table N k m e v ∧ p = N.ordered e v ∧ q = N.ordered m p ∧ z = N.ordered k q

theorem dValid (N : ZFCModel.{u}) (k z : Nat) :
    N.D (fun s => Valid N (s k) (s z)) := by
  unfold Valid
  repeat' first | apply dTable | apply D.orderedEq | apply D.some | apply D.both

theorem valid_iff : Valid M k z ↔ ∃ G : GroupCode M, G.carrier = k ∧ G.code = z := by
  constructor
  · rintro ⟨m,e,v,_,_,h,rfl,rfl,rfl⟩
    exact ⟨groupOfTable h,rfl,rfl⟩
  · rintro ⟨G,rfl,rfl⟩
    exact ⟨_,_,_,_,_,table_of_group G,rfl,rfl,rfl⟩

theorem group_injective {G H : GroupCode M} (h : G.code = H.code) : G = H := by
  cases G
  cases H
  obtain ⟨h₁,h⟩ := ordered_inj (M := M) h
  obtain ⟨h₂,h⟩ := ordered_inj (M := M) h
  obtain ⟨h₃,h₄⟩ := ordered_inj (M := M) h
  cases h₁
  cases h₂
  cases h₃
  cases h₄
  rfl

end IU16410.Spectrum
