import LoomMatrix
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open Fragment

def CountOps (V : ZFCModel.{0}) (U : V.obj) :=
  SmallIn V U V.omega ∧
  (∀ A B T, SmallIn V U A → SmallIn V U B → V.mem T U → V.Product A B T → SmallIn V U T) ∧
  (∀ A T, SmallIn V U A → V.mem T U → Family V A T → SmallIn V U T) ∧
  (∀ A T, SmallIn V U A → V.mem T U → V.sub T A → SmallIn V U T) ∧
  (∀ A, SmallIn V U A → (∃ i, V.mem i A) → ∃ w, V.mem w U ∧ V.Map w V.omega A ∧ V.Onto w V.omega A)

theorem bounded_count (h : Universe V k d H) (ω : V.mem V.omega H) (m : V.mem A H)
    (c : Count V A) : SmallIn V H A := by
  obtain ⟨f,g,l⟩ := c
  exact ⟨m,f,small_map h m g (fun _ i => h.transitive _ ω _ (g.2 _ i).1),g,l⟩

theorem regular_count (h : Universe V k d H) (ω : V.mem V.omega H) : CountOps V H := by
  refine ⟨bounded_count h ω ω (V.refl_bound _),fun _ _ _ a b t r =>
    bounded_count h ω t (count_product r a.count b.count),
    fun _ _ a t r => bounded_count h ω t (finite_subsets a.count (fun _ i => (r _).mp i)),
    fun _ _ a t r => bounded_count h ω t (ZFCModel.trans (sub_bound r) a.count),?_⟩
  intro A a u
  obtain ⟨w,g,n⟩ := onto_of_small a.count u
  exact ⟨w,small_map h ω g (fun _ i => h.transitive _ a.1 _ (g.2 _ i).1),g,n⟩

theorem local_stems (o : Operations V U) (c : CountOps V U) (v : ValidStems W S)
    (j : V.mem S U) : SmallIn V U S := by
  obtain ⟨e,p,f,l,_⟩ := c
  obtain ⟨D,d,t⟩ := o.finiteSets o.omega e.count
  have w := f _ _ e d t
  obtain ⟨A,a,r⟩ := o.product d d
  obtain ⟨B,b,h⟩ := o.product o.omega a
  obtain ⟨T,m,g⟩ := o.product o.omega b
  have y := p _ _ _ e (p _ _ _ e (p _ _ _ w w a r) b h) m g
  obtain ⟨K,z,u⟩ := o.finiteSets m y.count
  obtain ⟨_,bank,_⟩ := rounded_bank W
  apply l _ _ (f _ _ y z u) j
  intro s i
  obtain ⟨ns,hs⟩ := valid_sub v bank i
  refine (u _).mpr ⟨?_,hs⟩
  intro x ix
  obtain ⟨n,k,q,r',rfl,hn,hk,uq,ur⟩ := (bank _).mp (ns _ ix)
  exact (g _).mpr ⟨_,_,hn,(h _).mpr ⟨_,_,hk,(r _).mpr ⟨_,_,
    (t _).mpr ⟨down uq (small hk),finite_of_le (sub_bound uq) hk⟩,
    (t _).mpr ⟨down ur (small hn),finite_of_le (sub_bound ur) hn⟩,rfl⟩,rfl⟩,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
