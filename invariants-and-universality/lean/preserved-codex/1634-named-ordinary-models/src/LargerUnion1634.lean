import HistoryRows1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {K I X R A : ZFSet.{u}}

def BoundedRows (M K I X R : ZFSet.{u}) :=
    ∀ i ∈ I, ∃ D ∈ M, D ⊆ X ∧ Below M D K ∧ ∀ x ∈ X, pair i x ∈ R → x ∈ D

include B in
theorem Square.union (v : Square M K) (hx : X ∈ M) (hi : I ∈ M) (hr : R ∈ M)
    (rank : Ranked M (prod X K)) (small : Below M I K) (a : BoundedRows M K I X R)
    (ha : A ∈ M) (s : A ⊆ X) (cover : ∀ x ∈ A, ∃ i ∈ I, pair i x ∈ R) :
    Below M A K := by
  obtain ⟨E,w⟩ := B.space.power rank.1
  let Y := relation I E (Indexes M X R)
  have hy : Y ∈ M := B.rel hi w.1 (by unfold Indexes; internal_def)
  obtain ⟨F,hF,fn,f⟩ := Ranked.pick B (Ranked.power B rank w) hi hy (by
    intro i u
    obtain ⟨D,_,d,⟨g,hg,r⟩,p⟩ := a i u
    have ge : g ∈ E := (w.2 _).mpr ⟨hg,by
      intro z hz
      obtain ⟨x,t,n,b,rfl⟩ := mem_prod.mp (r.1.1 hz)
      exact pair_mem_prod.mpr ⟨d t,b⟩⟩
    refine ⟨_,ge,rel_mem.mpr ⟨u,ge,?_,fun _ _ _ _ _ _ => r.2 _ _ _⟩⟩
    intro x _ hx l
    obtain ⟨n,m,_⟩ := r.1.2 x (p x hx l)
    exact ⟨n,B.transitive v.mem (pair_mem_prod.mp (r.1.1 m)).2,m⟩)
  let L := relation (prod I K) A (fun z x => ∃ i ∈ M, ∃ d ∈ M, ∃ j ∈ M,
    z = pair i j ∧ pair i d ∈ F ∧ pair x j ∈ d)
  have pm := B.space.prod hi v.mem
  have lm : L ∈ M := B.rel pm ha (by internal_def)
  have u := v.mul B hi v.mem small (B.idBound v.mem)
  refine B.compose ha v.mem (B.reverse ha pm lm ?_ ?_ v.inf.1.1 v.mem u) u
  · intro x e
    obtain ⟨i,c,t⟩ := cover _ e
    obtain ⟨d,b,_⟩ := fn.2 i c
    obtain ⟨_,dc,p,_⟩ := rel_mem.mp (f b)
    obtain ⟨j,jm,k⟩ := p _ (B.transitive ha e) (s e) t
    have pairIn := pair_mem_prod.mpr ⟨c,(pair_mem_prod.mp (((w.2 _).mp dc).2 k)).2⟩
    exact ⟨_,pairIn,rel_mem.mpr ⟨pairIn,e,_,B.transitive hi c,_,B.transitive w.1 dc,_,jm,rfl,b,k⟩⟩
  intro z x y p q
  obtain ⟨_,a,i,_,d,_,j,jm,rfl,c,b⟩ := rel_mem.mp p
  obtain ⟨_,t,_,_,d',_,_,_,e,c',b'⟩ := rel_mem.mp q
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  rw [func_single fn c' c] at b'
  exact (rel_mem.mp (f c)).2.2.2 x (B.transitive ha a) y (B.transitive ha t) j jm b b'

include B in
theorem Ground.image_bound (v : Square M K) (hi : I ∈ M) (ha : A ∈ M)
    (hr : R ∈ M) (small : Below M I K) (f : ∀ i x y, pair i x ∈ R → pair i y ∈ R → x = y)
    (cover : ∀ x ∈ A, ∃ i ∈ I, pair i x ∈ R) : Below M A K :=
  B.compose ha v.mem (B.reverse ha hi hr cover f v.inf.1.1 v.mem small) small

end IU1634.Internal
