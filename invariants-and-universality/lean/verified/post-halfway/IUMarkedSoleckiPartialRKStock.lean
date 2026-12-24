import IUMarkedSoleckiSmallCellsStock

namespace InvariantsUniversality.MarkedFreeze.Solecki
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open ExhaustionRoster (FiniteRows)
open scoped Classical Topology
noncomputable section

variable {I : BorelNatIdeal} {A : ℕ→Set Cantor} (W : ∀ n,SmallWitness I (A n))

private theorem ideal_finiteUnion (F : Finset ℕ) (S : ℕ→Set ℕ) (h : ∀ i,I.small (S i)) :
    I.small (⋃ n ∈ (↑F : Set ℕ),S n) := by
  induction F using Finset.induction_on with
  | empty => simpa using I.finite ∅ finite_empty
  | insert n F hn ih =>
    have e : (⋃ j ∈ (↑(insert n F) : Set ℕ),S j)=S n ∪ ⋃ j∈(↑F : Set ℕ),S j := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        obtain ⟨hj,hS⟩ := mem_iUnion.mp hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Or.inl hS
        · exact Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hS⟩⟩)
      · rintro (hx|hx)
        · exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨Finset.mem_insert_self _ _,hx⟩⟩
        · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
          obtain ⟨hj,hs⟩ := mem_iUnion.mp hj
          exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_insert_of_mem hj,hs⟩⟩
    rw [e]
    exact I.union _ _ (h n) ih

def cellUnion (D : Set (ℕ×ℕ)) : Set ℕ := ⋃ p∈D,(↑((cellFor W p).sites W) : Set ℕ)

theorem cellUnion_small_of_bounded {D : Set (ℕ×ℕ)} (hD : FiniteRows D) :
    I.small (cellUnion W D) := by
  obtain ⟨n,hn⟩ := hD
  apply I.mono _ _ ?_ (ideal_finiteUnion (Finset.range n) (fun i=>(W i).S) (fun i=>(W i).ideal))
  intro j hj
  obtain ⟨p,hp⟩ := mem_iUnion.mp hj
  obtain ⟨hp,hj⟩ := mem_iUnion.mp hp
  obtain ⟨l,hl⟩ := mem_iUnion.mp (Cell.sites_support W _ hj)
  obtain ⟨hl,hkl⟩ := mem_iUnion.mp hl
  exact mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨Finset.mem_range.mpr
    ((Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans_lt (hn p hp)),hkl⟩⟩

theorem cell_site_unique (p q : ℕ×ℕ) (j : ℕ)
    (hp : j∈(cellFor W p).sites W) (hq : j∈(cellFor W q).sites W) : p=q := by
  by_contra h
  exact Finset.disjoint_left.mp (cells_disjoint W h) hp hq

theorem high_cell_avoids_finite {D : Set (ℕ×ℕ)} (hD : ¬ FiniteRows D)
    (L : Finset ℕ) (n : ℕ) :
    ∃ p∈D,n≤p.1 ∧ Disjoint L ((cellFor W p).sites W) := by
  let r (j : ℕ) : ℕ :=
    if h : ∃ p : ℕ×ℕ,j∈(cellFor W p).sites W then h.choose.1 else 0
  let k := max n (L.sup r+1)
  have he : ∃ p∈D,k≤p.1 := by
    by_contra! h
    exact hD ⟨k,h⟩
  obtain ⟨p,hp,hp'⟩ := he
  refine ⟨p,hp,(le_max_left _ _).trans hp',Finset.disjoint_left.mpr fun j hj hcell=>?_⟩
  have hExists : ∃ q : ℕ×ℕ,j∈(cellFor W q).sites W := ⟨p,hcell⟩
  have heq := cell_site_unique W p hExists.choose j hcell hExists.choose_spec
  have hle := Finset.le_sup (f:=r) hj
  have hr : r j=hExists.choose.1 := dite_eq_left hExists
  rw [hr,←heq] at hle
  exact Nat.not_succ_le_self _ ((le_max_right _ _).trans (hp'.trans hle))

def cellReadSet {D : Set (ℕ×ℕ)} {p : ℕ×ℕ} (_hp : p∈D) (n : Fin (p.1+1)) :
    Set (cellUnion W D→Bool) :=
  let P := (cellFor W p).patterns n
  {z | ∀ i : cellUnion W D,i.val∈P.sites → z i=P.bits i.val}

theorem cellReadSet_open {D : Set (ℕ×ℕ)} {p : ℕ×ℕ} (hp : p∈D) (n : Fin (p.1+1)) :
    IsOpen (cellReadSet W hp n) := by
  let P := (cellFor W p).patterns n
  let F := P.sites.preimage (Subtype.val : cellUnion W D→ℕ) Subtype.val_injective.injOn
  have he : cellReadSet W hp n = (F : Set (cellUnion W D)).pi (fun j=>{P.bits j.val}) := by
    ext z
    change (∀ i : cellUnion W D,i.val∈P.sites→z i=P.bits i.val) ↔ _
    exact ⟨fun h i hi=>h i (Finset.mem_preimage.mp hi),
      fun h i hi=>h i (Finset.mem_preimage.mpr hi)⟩
  rw [he]
  exact isOpen_set_pi F.finite_toSet fun _ _=>isOpen_discrete _

def readHigh (D : Set (ℕ×ℕ)) (n k : ℕ) : Set (cellUnion W D→Bool) :=
  ⋃ p : {p : ℕ×ℕ | p∈D ∧ n≤p.1 ∧ k≤p.1},
    cellReadSet W p.property.1 ⟨n,Nat.lt_succ_of_le p.property.2.1⟩

theorem readHigh_open (D : Set (ℕ×ℕ)) (n k : ℕ) : IsOpen (readHigh W D n k) :=
  isOpen_iUnion fun _=>cellReadSet_open W _ _

theorem readHigh_dense {D : Set (ℕ×ℕ)} (hD : ¬ FiniteRows D) (n k : ℕ) :
    Dense (readHigh W D n k) := by
  apply dense_iff_inter_open.mpr
  intro U oU hU
  obtain ⟨x,hx⟩ := hU
  obtain ⟨L,V,oV,hV⟩ := isOpen_pi_iff.mp oU x hx
  let L' := L.image (Subtype.val : cellUnion W D→ℕ)
  obtain ⟨p,hp,hbound,havoid⟩ := high_cell_avoids_finite W hD L' (max n k)
  let pp : {p : ℕ×ℕ | p∈D ∧ n≤p.1 ∧ k≤p.1} :=
    ⟨p,hp,(le_max_left n k).trans hbound,(le_max_right n k).trans hbound⟩
  let j : Fin (p.1+1) := ⟨n,Nat.lt_succ_of_le pp.property.2.1⟩
  let P := (cellFor W p).patterns j
  let z (i : cellUnion W D) := if i.val∈P.sites then P.bits i.val else x i
  have hJ : z∈(L : Set (cellUnion W D)).pi V := by
    intro i hi
    have hn : i.val∉P.sites := fun hh=>
      Finset.disjoint_left.mp havoid (Finset.mem_image_of_mem _ hi) (Cell.pattern_sites W _ j hh)
    simpa [z,hn] using (oV i hi).2
  refine ⟨z,hV hJ,mem_iUnion.mpr ⟨pp,?_⟩⟩
  exact fun i hi=>ite_eq_left hi

theorem cellUnion_not_small_of_unbounded (hA : ¬ Small I (⋃ n,A n))
    {D : Set (ℕ×ℕ)} (hD : ¬ FiniteRows D) :
    ¬ I.small (cellUnion W D) := by
  intro hc
  let Z := cellUnion W D
  have hn : ¬ IsMeagre (project Z '' ⋃ n,A n) := fun hm=>hA ⟨Z,hc,hm⟩
  have hr : (⋂ n : ℕ,⋂ k : ℕ,readHigh W D n k) ∈ residual (Z→Bool) :=
    countable_iInter_mem.mpr fun n=>countable_iInter_mem.mpr fun k=>
      residual_of_dense_open (readHigh_open W D n k) (readHigh_dense W hD n k)
  have hMeet : ((project Z '' ⋃ n,A n) ∩ ⋂ n : ℕ,⋂ k : ℕ,readHigh W D n k).Nonempty := by
    by_contra h
    apply hn
    change (project Z '' ⋃ n,A n)ᶜ ∈ residual _
    exact mem_of_superset hr (fun y hy hA=>h ⟨y,hA,hy⟩)
  obtain ⟨y,⟨x,hx,rfl⟩,hAll⟩ := hMeet
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  apply (disjoint_left.mp (W n).avoid) (mem_image_of_mem _ hn)
  apply mem_iInter.mpr
  intro k
  have hk := mem_iInter.mp (mem_iInter.mp hAll n) k
  obtain ⟨p,hp⟩ := mem_iUnion.mp hk
  let j : Fin (p.val.1+1) := ⟨n,Nat.lt_succ_of_le p.property.2.1⟩
  let P := (cellFor W p.val).patterns j
  refine (W n).decreasing p.property.2.2 (P.forces (project (W n).S x) ?_)
  intro i hi
  have hZ : i.val∈Z := mem_iUnion.mpr ⟨p.val,mem_iUnion.mpr ⟨p.property.1,
    Cell.pattern_sites W _ j hi⟩⟩
  exact hp ⟨i.val,hZ⟩ hi

theorem cellUnion_exact (hA : ¬ Small I (⋃ n,A n)) (D : Set (ℕ×ℕ)) :
    FiniteRows D ↔ I.small (cellUnion W D) :=
  ⟨cellUnion_small_of_bounded W,fun h=> Classical.byContradiction fun hD=>
    cellUnion_not_small_of_unbounded W hA hD h⟩

end
end InvariantsUniversality.MarkedFreeze.Solecki

#print axioms InvariantsUniversality.MarkedFreeze.Solecki.cellUnion_exact
