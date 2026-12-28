import GroundGrid1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

/- Countable unions witnessed by one coded family of enumerators. -/
variable (B : Ground M l) {I X T A R : ZFSet.{u}}

def Indexes (M X R i f : ZFSet.{u}) :=
  (∀ x ∈ M, x ∈ X → pair i x ∈ R → ∃ n ∈ M, pair x n ∈ f) ∧
  (∀ x ∈ M, ∀ y ∈ M, ∀ n ∈ M, pair x n ∈ f → pair y n ∈ f → x = y)

def NumberedRows (M I X R : ZFSet.{u}) :=
  ∀ i ∈ I, ∃ D ∈ M, D ⊆ X ∧ Below M D omega ∧
    ∀ x ∈ X, pair i x ∈ R → x ∈ D

include B in
theorem Ground.numbers (hx : X ∈ M) (hi : I ∈ M) (hr : R ∈ M)
    (k : Ranked M (prod X omega)) (a : NumberedRows M I X R) :
    ∃ E ∈ M, ∃ F ∈ M, IsFunc I E F ∧
      ∀ i ∈ I, ∀ f, pair i f ∈ F → f ⊆ prod X omega ∧ Indexes M X R i f := by
  obtain ⟨E,w⟩ := B.space.power k.1
  let Y := relation I E (Indexes M X R)
  have hy : Y ∈ M := B.rel hi w.1 (by unfold Indexes; internal_def)
  obtain ⟨F,hF,fn,f⟩ := Ranked.pick B (Ranked.power B k w) hi hy (by
    intro i u
    obtain ⟨D,_,s,⟨g,hg,v⟩,p⟩ := a i u
    have ge : g ∈ E := (w.2 _).mpr ⟨hg,by
      intro z hz
      obtain ⟨x,t,n,b,rfl⟩ := mem_prod.mp (v.1.1 hz)
      exact pair_mem_prod.mpr ⟨s t,b⟩⟩
    refine ⟨_,ge,rel_mem.mpr ⟨u,ge,?_,fun _ _ _ _ _ _ => v.2 _ _ _⟩⟩
    intro x _ hx l
    obtain ⟨n,m,_⟩ := v.1.2 x (p x hx l)
    exact ⟨n,B.transitive B.nat (pair_mem_prod.mp (v.1.1 m)).2,m⟩)
  exact ⟨E,w.1,F,hF,fn,fun _ _ _ l => ⟨((w.2 _).mp (rel_mem.mp (f l)).2.1).2,
    (rel_mem.mp (f l)).2.2⟩⟩

def Address (M I F G p x : ZFSet.{u}) :=
  ∃ i ∈ M, ∃ f ∈ M, ∃ m ∈ M, ∃ n ∈ M, i ∈ I ∧ pair i f ∈ F ∧
    pair i m ∈ G ∧ pair x n ∈ f ∧ p = pair m n

include B in
theorem Ground.countable_union (hx : X ∈ M) (hi : I ∈ M) (hr : R ∈ M)
    (k : Ranked M (prod X omega)) (small : Below M I omega) (a : NumberedRows M I X R)
    (ha : A ∈ M) (s : A ⊆ X) (cover : ∀ x ∈ A, ∃ i ∈ I, pair i x ∈ R) :
    Below M A omega := by
  obtain ⟨E,he,F,hf,w,h⟩ := B.numbers hx hi hr k a
  obtain ⟨G,hg,v⟩ := small
  let D := relation grid A (Address M I F G)
  have hm := B.space.prod B.nat B.nat
  have hd : D ∈ M := B.rel hm ha (by unfold Address; internal_def)
  have bound := B.grid_small
  refine B.compose ha B.nat (B.reverse ha hm hd ?_ ?_ B.natInfinite.1.1 B.nat bound) bound
  · intro x u
    obtain ⟨i,z,q⟩ := cover x u
    obtain ⟨m,t,_⟩ := v.1.2 i z
    obtain ⟨f,l,_⟩ := w.2 i z
    obtain ⟨sub,j,_⟩ := h _ z _ l
    obtain ⟨n,hn,p⟩ := j x (B.transitive ha u) (s u) q
    have mm := (pair_mem_prod.mp (v.1.1 t)).2
    have d := pair_mem_prod.mpr ⟨mm,(pair_mem_prod.mp (sub p)).2⟩
    exact ⟨_,d,rel_mem.mpr ⟨d,u,_,B.transitive hi z,_,B.transitive he (pair_mem_prod.mp (w.1 l)).2,
      _,B.transitive B.nat mm,_,hn,z,l,t,p,rfl⟩⟩
  intro p x y q r
  obtain ⟨_,xx,i,_,f,_,m,_,n,hn,z,l,t,a,e⟩ := rel_mem.mp q
  obtain ⟨_,yy,j,_,g,_,m',_,n',_,_,l',t',a',e'⟩ := rel_mem.mp r
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (e.symm.trans e')
  have ij := v.2 _ _ _ t' t
  subst j
  have eq := func_single w l' l
  subst g
  exact (h _ z _ l).2.2 x (B.transitive ha xx) y (B.transitive ha yy) n hn a a'

end IU1634.Internal
