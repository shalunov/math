import IU13BWAtomic
import IU13BWMember

/-! The actual set of paired name values is functional and injective.
It preserves and reflects membership in the original extension. -/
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

include w in
theorem through_pairs (o : M.Ordinal θ) (lim : ∀ i, M.mem i θ → M.mem (M.succ i) θ)
    (h : levels M θ H) (n : M.isTrans N) (e : Elementary M (M.app H θ) N j)
    (md : M.mem C.carrier (M.app H θ)) (mr : M.mem C.edges (M.app H θ))
    (fr : M.app j C.edges = C.edges)
    (fix : ∀ p, Q.valid p → M.app j p = p) (tf : Same A g W T)
    {J L₁ L₂ : (extension A g).obj} (v : Paired A g T (M.app H θ) N j L₁ L₂ J)
    {U' Y' : (extension A g).obj} (a : (extension A g).atPair J U U')
    (b' : (extension A g).atPair J Y Y') :
    (U' = Y' ↔ U = Y) ∧ ((extension A g).mem U' Y' ↔ (extension A g).mem U Y) := by
  obtain ⟨u,mu,k,k'⟩ := (v.2.2.2.2.2.2 _ _).mp a
  obtain ⟨z,mz,r,r'⟩ := (v.2.2.2.2.2.2 _ _).mp b'
  have t := interpreted A g C w tf (h.trans o (at_top _ _)) mu mz k r
  have t' := interpreted A g C w tf n (e.1.2 _ mu).1 (e.1.2 _ mz).1 k' r'
  have cmp (p) (hp : p ∈ W) :=
    atomic C o lim h n e md mr fr (w.valid p hp) (fix p (w.valid p hp)) mu mz
  rw [t'.1,t.1,t'.2,t.2]
  exact ⟨exists_congr fun p => and_congr_right fun hp => (cmp p hp).1,
    exists_congr fun p => and_congr_right fun hp => (cmp p hp).2⟩

def AtomicMap (E : ZFCModel.{0}) (X Z J : E.obj) :=
  E.Map J X Z ∧ E.InjOn J X ∧ ∀ x y, E.mem x X → E.mem y X →
    (E.mem (E.app J x) (E.app J y) ↔ E.mem x y)

include w in
theorem paired_embedding (o : M.Ordinal θ) (lim : ∀ i, M.mem i θ → M.mem (M.succ i) θ)
    (h : levels M θ H) (n : M.isTrans N) (e : Elementary M (M.app H θ) N j)
    (md : M.mem C.carrier (M.app H θ)) (mr : M.mem C.edges (M.app H θ))
    (fr : M.app j C.edges = C.edges)
    (fix : ∀ p, Q.valid p → M.app j p = p) (tf : Same A g W T)
    {J L₁ L₂ : (extension A g).obj} (v : Paired A g T (M.app H θ) N j L₁ L₂ J) :
    AtomicMap (extension A g) L₁ L₂ J := by
  let E := extension A g
  have cmp {u x y z} (a : E.atPair J u x) (b₁ : E.atPair J y z) :=
    through_pairs A g C w o lim h n e md mr fr fix tf v a b₁
  have rel : E.Rel L₁ L₂ J (E.atPair J) := ⟨v.2.2.2.2.1,fun _ _ _ _ => Iff.rfl⟩
  have m : E.Map J L₁ L₂ := by
    apply (rel.map ?_).1
    intro x hx
    obtain ⟨y,hy⟩ := v.2.2.2.2.2.1 _ hx
    obtain ⟨u,z,_,mz,a⟩ := rel.1 _ hy
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := E) a
    exact ⟨_,mz,hy,fun _ _ r => (cmp r hy).1.mpr rfl⟩
  exact ⟨m,fun _ _ a b => (cmp (m.2 _ a).2 (m.2 _ b).2).1.mp,
    fun _ _ a b => (cmp (m.2 _ a).2 (m.2 _ b).2).2⟩

end IU13B1.SmallNames
