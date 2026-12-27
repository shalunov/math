import IU1772CoverageCone
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}

/-! Plant a genuinely new vertex with a prescribed ground set of
neighbours. Edges between old vertices are fixed in both directions. -/

def plant (z f S : ZFSet.{u}) :=
  f ∪ (prod {z} (insert z S) ∪ prod S {z})

theorem plant_iff :
    pair x y ∈ plant z f A ↔
      pair x y ∈ f ∨ (x = z ∧ (y = z ∨ y ∈ A)) ∨ (x ∈ A ∧ y = z) := by
  rw [plant,mem_union,mem_union,pair_mem_prod,pair_mem_prod,mem_singleton,mem_singleton,mem_insert_iff]

theorem plant_edge (h : Graph a f) (fresh : z ∉ a) (hw : w ∈ a) :
    (pair z w ∈ plant z f A ↔ w ∈ A) ∧ (pair w z ∈ plant z f A ↔ w ∈ A) := by
  have ne : w ≠ z := fun e => fresh (e ▸ hw)
  have k : pair z w ∉ f := fun l => fresh (pair_mem_prod.mp (h.1 l)).1
  have m : pair w z ∉ f := fun l => fresh (pair_mem_prod.mp (h.1 l)).2
  simp [plant_iff,k,m,ne]

theorem plant_graph (h : Graph a f) (sub : A ⊆ a) (fresh : z ∉ a) :
    Graph (insert z a) (plant z f A) ∧ Induced (insert z a) (plant z f A) a f := by
  have lift (y : ZFSet.{u}) (hy : y ∈ a) : y ∈ insert z a := mem_insert_of_mem _ hy
  have new := mem_insert z a
  refine ⟨⟨?_,?_,?_⟩,lift,?_⟩
  · intro u hu
    rcases mem_union.mp hu with old|k
    · obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (h.1 old)
      exact pair_mem_prod.mpr ⟨lift _ hx,lift _ hy⟩
    rcases mem_union.mp k with l|l
    · obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp l
      rw [mem_singleton.mp hx]
      refine pair_mem_prod.mpr ⟨new,?_⟩
      rcases mem_insert_iff.mp hy with rfl|i
      · exact new
      exact lift _ (sub i)
    · obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp l
      rw [mem_singleton.mp hy]
      exact pair_mem_prod.mpr ⟨lift _ (sub hx),new⟩
  · intro x hx
    rcases mem_insert_iff.mp hx with rfl|i
    · exact plant_iff.mpr (.inr (.inl ⟨rfl,.inl rfl⟩))
    exact mem_union.mpr (.inl (h.2.1 x i))
  · intro x _ y _ e
    apply plant_iff.mpr
    rcases plant_iff.mp e with k|⟨rfl,l⟩|⟨m,rfl⟩
    · obtain ⟨u,v⟩ := pair_mem_prod.mp (h.1 k)
      exact .inl (h.2.2 x u y v k)
    · rcases l with rfl|l
      · exact .inr (.inl ⟨rfl,.inl rfl⟩)
      exact .inr (.inr ⟨l,rfl⟩)
    · exact .inr (.inl ⟨rfl,.inr m⟩)
  · intro x hx y hy
    have k : x ≠ z := fun e => fresh (e ▸ hx)
    have l : y ≠ z := fun e => fresh (e ▸ hy)
    simp [plant_iff,k,l]

theorem plant_first (W : Space M) (hd : D ∈ M) (dn : D ∈ n) (hi : i ∈ D)
    (hn : n ∈ M) (reg : Regular M n) (ht : t ∈ M) (hy : Pow M (prod t t) Y)
    (h : pair a f ∈ first M n t Y) (ha : A ∈ M) (sub : A ⊆ a) (hz : z ∈ t) (fresh : z ∉ a) :
    let v := pair (insert z a) (plant z f A)
    v ∈ first M n t Y ∧ pair v (pair a f) ∈ (firstOrder W hn ht hy).orderCode := by
  intro v
  obtain ⟨l,m,s,k,g⟩ := (first_iff hy).mp h
  have zm := W.down ht hz
  have sm := singleton_mem W zm
  have vm := insert_mem W zm m
  have fm := W.union k (W.union (W.prod sm (insert_mem W zm ha)) (W.prod ha sm))
  obtain ⟨new,ind⟩ := plant_graph g sub fresh
  have u : v ∈ first M n t Y := by
    refine (first_iff hy).mpr ⟨?_,vm,room W hd dn hi hn reg s zm fresh,fm,new⟩
    intro x hx
    rcases mem_insert_iff.mp hx with rfl|e
    · exact hz
    exact l e
  exact ⟨u,rel_pair.mpr ⟨u,h,(cmp_iff vm fm m k).mpr ind⟩⟩

end MixedBV.Ground.Relative.Native.Signed
end
