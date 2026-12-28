import ActiveList1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {I V X Y F D T L k : ZFSet.{u}}

include U in
theorem pad_func (im : I ∈ M) (vm : V ∈ M) (tm : T ∈ M) (sub : T ⊆ prod I V)
    (f : ∀ i x y, pair i x ∈ T → pair i y ∈ T → x = y) (t : k ∈ V) :
    ∃ H ∈ M, IsFunc I V H ∧ T ⊆ H ∧ ∀ i x, pair i x ∈ H → pair i x ∈ T ∨ x = k := by
  let H := relation I V (fun i x => pair i x ∈ T ∨ (x = k ∧ ¬∃ y ∈ V, pair i y ∈ T))
  have w := two tm (U.down vm t)
  have v := (w.cons vm).cons im
  have hm : H ∈ M := relation_mem U im vm w (by space_def U v)
  have s : T ⊆ H := by
    intro z m
    obtain ⟨i,h,x,e,rfl⟩ := mem_prod.mp (sub m)
    exact rel_mem.mpr ⟨h,e,Or.inl m⟩
  refine ⟨H,hm,⟨fun _ m => (mem_sep.mp m).1,?_⟩,s,fun _ _ m => (rel_mem.mp m).2.2.imp_right And.left⟩
  intro i a
  by_cases e : ∃ y ∈ V, pair i y ∈ T
  · obtain ⟨y,b,m⟩ := e
    exact ⟨_,s m,fun x r => f i x y ((rel_mem.mp r).2.2.resolve_right (fun p => p.2 ⟨_,b,m⟩)) m⟩
  refine ⟨k,rel_mem.mpr ⟨a,t,Or.inr ⟨rfl,e⟩⟩,?_⟩
  intro y m
  obtain ⟨_,b,d⟩ := rel_mem.mp m
  exact (d.resolve_left (fun m => e ⟨y,b,m⟩)).1

def Enumerates (I X D F Y L p v : ZFSet.{u}) :=
  ∃ i ∈ I, ∃ n ∈ omega, p = pair i n ∧ ∃ A ∈ Y, pair i A ∈ F ∧
    ∃ z ∈ X, pair i z ∈ D ∧ pair z n ∈ A ∧ pair z v ∈ L

include U in
theorem number_rows (im : I ∈ M) (vm : V ∈ M) (wm : omega ∈ M) (xm : X ∈ M)
    (ym : Y ∈ M) (dm : D ∈ M) (fm : F ∈ M) (lm : L ∈ M) (l : IsFunc X V L)
    (f : IsFunc I Y F) (un : ∀ A ∈ Y, ∀ z w n, pair z n ∈ A → pair w n ∈ A → z = w)
    (e : ∀ i A, pair i A ∈ F → ∀ z ∈ X, pair i z ∈ D → ∃ n ∈ omega, pair z n ∈ A)
    (t : k ∈ V) :
    ∃ H ∈ M, IsFunc (prod I omega) V H ∧
      ∀ i ∈ I, ∀ v, v ≠ k →
        ((∃ n ∈ omega, pair (pair i n) v ∈ H) ↔ ∃ z ∈ X, pair i z ∈ D ∧ pair z v ∈ L) := by
  let T := relation (prod I omega) V (Enumerates I X D F Y L)
  have p := U.prod im wm
  have a := ((((two fm lm).cons dm).cons ym).cons xm).cons im
  have b := a.cons wm
  have v := (b.cons vm).cons p
  have tm : T ∈ M := relation_mem U p vm b (by unfold Enumerates; space_def U v)
  obtain ⟨H,hm,h,s,r⟩ := pad_func U p vm tm (fun _ m => (mem_sep.mp m).1) (by
    intro y x z j q
    obtain ⟨_,_,i,_,n,_,rfl,A,c,k,_,_,_,b,g⟩ := rel_mem.mp j
    obtain ⟨_,_,_,_,_,_,u,_,_,k',_,_,_,b',g'⟩ := rel_mem.mp q
    obtain ⟨rfl,rfl⟩ := pair_inj.mp u
    exact func_single l g ((un A c _ _ _ (func_single f k' k ▸ b') b) ▸ g')) t
  refine ⟨_,hm,h,?_⟩
  intro i j x ne
  constructor
  · rintro ⟨n,_,m⟩
    obtain ⟨_,_,_,_,_,_,u,_,_,_,z,a,b,_,c⟩ := rel_mem.mp ((r _ _ m).resolve_right ne)
    exact ⟨z,a,(pair_inj.mp u).1.symm ▸ b,c⟩
  rintro ⟨z,u,d,g⟩
  obtain ⟨A,k,_⟩ := f.2 i j
  obtain ⟨n,r,b⟩ := e _ _ k _ u d
  exact ⟨n,r,s (rel_mem.mpr ⟨pair_mem_prod.mpr ⟨j,r⟩,(pair_mem_prod.mp (l.1 g)).2,
    i,j,n,r,rfl,A,(pair_mem_prod.mp (f.1 k)).2,k,z,u,d,b,g⟩)⟩

end IU1634.Internal
