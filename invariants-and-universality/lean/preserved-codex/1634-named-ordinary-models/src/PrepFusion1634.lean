import PrepDomain1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {a b c t Z : ZFSet.{u}} {P : InternalForcing M} (B : Ground M l)

def Descent.term (s : Descent P Z) (n : ℕ) : P.Conditions :=
  ⟨(s.1.2 _ (number_mem n)).choose,
    (pair_mem_prod.mp (s.1.1 (s.1.2 _ (number_mem n)).choose_spec.1)).2⟩

theorem Descent.at_term (s : Descent P Z) (n : ℕ) : pair (number n) (s.term n).val ∈ Z :=
  (s.1.2 _ (number_mem n)).choose_spec.1

theorem Descent.le (s : Descent P Z) {m n : ℕ} (h : m ≤ n) : P.le (s.term n) (s.term m) := by
  induction h with
  | refl => exact P.refl _
  | @step n _ ih =>
    exact P.trans (p := s.term (n+1)) (q := s.term n) (r := s.term m)
      (s.2 _ (number_mem n) _ _ (s.at_term n) (s.at_term (n+1))) ih

def Fusion (M t Z : ZFSet.{u}) :=
  relation t digits (fun x y => ∃ n ∈ M, ∃ p ∈ M, pair n p ∈ Z ∧ pair x y ∈ p)

include B in
theorem fusion_read (h : IsCohen M t a P) (s : Descent P Z) (x y) :
    pair x y ∈ Fusion M t Z ↔ ∃ n, pair x y ∈ (s.term n).val := by
  constructor
  · intro k
    obtain ⟨_,_,n,_,p,_,w,e⟩ := rel_mem.mp k
    obtain ⟨i,rfl⟩ := numbered (pair_mem_prod.mp (s.1.1 w)).1
    exact ⟨i,func_single s.1 w (s.at_term i) ▸ e⟩
  rintro ⟨n,e⟩
  obtain ⟨D,hd,k⟩ := IsCohen.typed h (s.term n)
  have u := pair_mem_prod.mp (k.1 e)
  exact rel_mem.mpr ⟨hd u.1,u.2,_,B.transitive B.nat (number_mem n),
    _,B.transitive P.carrier_mem (s.term n).property,s.at_term n,e⟩

include B in
theorem fusion_func (h : IsCohen M t a P) (s : Descent P Z) :
    IsFunc (PrepDomain M t Z) digits (Fusion M t Z) := by
  constructor
  · intro z hz
    unfold Fusion relation at hz
    obtain ⟨_,x,hx,y,hy,rfl,n,hn,p,hp,k,u⟩ := mem_sep.mp hz
    have hm := B.transitive B.bits hy
    exact pair_mem_prod.mpr ⟨mem_sep.mpr ⟨hx,n,hn,rel_mem.mpr
      ⟨(pair_mem_prod.mp (s.1.1 k)).1,hx,p,hp,y,hm,k,u⟩⟩,hy⟩
  intro x hx
  obtain ⟨m,n,hn,w⟩ := mem_sep.mp hx
  obtain ⟨_,_,p,hp,y,_,k,u⟩ := rel_mem.mp w
  obtain ⟨D,_,v⟩ := IsCohen.typed h ⟨_,(pair_mem_prod.mp (s.1.1 k)).2⟩
  have hy : pair x y ∈ Fusion M t Z := rel_mem.mpr
    ⟨m,(pair_mem_prod.mp (v.1 u)).2,n,hn,p,hp,k,u⟩
  refine ⟨y,hy,fun z hz => ?_⟩
  obtain ⟨i,hi⟩ := (fusion_read B h s _ _).mp hy
  obtain ⟨j,hj⟩ := (fusion_read B h s _ _).mp hz
  obtain ⟨_,_,f⟩ := IsCohen.typed h (s.term (max i j))
  exact func_single f ((h.order _ _).mp (s.le (le_max_right i j)) hj)
    ((h.order _ _).mp (s.le (le_max_left i j)) hi)

include B in
theorem prep_fusion (v : Levels M l a b c t) (h : IsCohen M t a P)
    (hz : Z ∈ M) (s : Descent P Z) :
    ∃ p : P.Conditions, p.val = Fusion M t Z ∧ ∀ n, P.le p (s.term n) := by
  obtain ⟨hm,k⟩ := B.prep_domain v h hz s.1
  have r : Fusion M t Z ∈ M := B.rel v.high.1 B.bits (by internal_def)
  have m : Fusion M t Z ∈ P.carrier := (h.cond _).mpr
    ⟨r,_,hm,(fun _ x => (mem_sep.mp x).1),k,fusion_func B h s⟩
  refine ⟨⟨_,m⟩,rfl,fun n => (h.order _ _).mpr ?_⟩
  intro z l
  obtain ⟨_,_,f⟩ := IsCohen.typed h (s.term n)
  obtain ⟨x,_,y,_,rfl⟩ := mem_prod.mp (f.1 l)
  exact (fusion_read B h s x y).mpr ⟨n,l⟩

end IU1634.Internal
