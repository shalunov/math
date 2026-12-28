import FiniteCover1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P Q R : InternalForcing M} (J : IsProduct P Q R)
    {X Y H σ A a b c t : ZFSet.{u}}

include B in
theorem Ground.times_omega (hy : Y ∈ M) (k : Below M Y omega) :
    Below M (prod Y omega) omega := by
  obtain ⟨F,hF,v⟩ := k
  let f := fun z w => ∃ y ∈ M, ∃ m ∈ M, ∃ n ∈ M,
    z = pair y n ∧ w = pair m n ∧ pair y m ∈ F
  have hm := B.space.prod hy B.nat
  have u := B.space.prod B.nat B.nat
  have r : relation (prod Y omega) grid f ∈ M := B.rel hm u (by unfold f; internal_def)
  refine B.compose hm B.nat ⟨_,r,⟨?_,?_⟩,?_⟩ B.grid_small
  · exact fun _ h => (mem_sep.mp h).1
  · intro z hz
    obtain ⟨y,i,n,j,rfl⟩ := mem_prod.mp hz
    obtain ⟨m,l,_⟩ := v.1.2 y i
    have a := (pair_mem_prod.mp (v.1.1 l)).2
    refine ⟨pair m n,rel_mem.mpr ⟨hz,pair_mem_prod.mpr ⟨a,j⟩,_,B.transitive hy i,
      _,B.transitive B.nat a,_,B.transitive B.nat j,rfl,rfl,l⟩,?_⟩
    intro w hw
    obtain ⟨_,_,_,_,m',_,_,_,eq,rfl,k⟩ := rel_mem.mp hw
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    rw [func_single v.1 k l]
  intro i j z h k
  obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl,p⟩ := rel_mem.mp h
  obtain ⟨_,_,_,_,_,_,_,_,rfl,e,q⟩ := rel_mem.mp k
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact pair_inj.mpr ⟨v.2 _ _ _ p q,rfl⟩

include B J in
theorem product_schedule (v : Levels M l a b c t) (h : Reading R X Y σ H)
    (u : IsCohen M t a P) (w : IsCohen M A omega Q) (small : Below M Y omega)
    {G : Set R.Conditions} (g : Generic R G) (p₀ : P.Conditions) (q : Q.Conditions)
    (valid : J.pack p₀ q ∈ G) (z : Separates R H (J.pack p₀ q)) :
    ∃ p ∈ J.left G, P.le p p₀ ∧ ∀ i ∈ Y, ∀ k ∈ omega,
      Below M (Choices P Q X H p.val q.val i k) omega := by
  have hm := B.space.prod h.right B.nat
  have d := requirements_mem B P Q q h.left h.right h.mem
  have r (p : P.Conditions) {i k} (hi : i ∈ Y) (hk : k ∈ omega) :=
    requirements_iff B (X := X) (H := H) P Q p q hi h.right hk
  have m (p : P.Conditions) {i k} (hi : i ∈ Y) (hk : k ∈ omega) :=
    choices_mem B P Q h.left h.mem (P.down P.carrier_mem p.property)
      (Q.down Q.carrier_mem q.property) (B.transitive h.right hi) (B.transitive B.nat hk)
  have gl := (J.project (B.axioms.basic.checkFragment R).toGroundBase g).1
  obtain ⟨p,hp,l,e⟩ := prep_meet B v u hm (B.times_omega h.right small) d gl p₀ ⟨q,valid⟩ (by
    intro j hj p lp
    obtain ⟨i,hi,k,hk,rfl⟩ := mem_prod.mp hj
    obtain ⟨x,y,a⟩ := finite_refinement B J h w p₀ q z p lp i hk
    obtain ⟨n,hn,f,hf,g⟩ := B.finite_small (m x hi hk) a
    have a' : Below M (Choices P Q X H x.val q.val i k) omega :=
      B.compose (m x hi hk) B.nat ⟨_,hf,g⟩
        (B.below_sub (B.transitive B.nat hn) B.nat (fun _ b => B.natInfinite.1.1.1 _ hn _ b))
    obtain ⟨f,hf,g⟩ := a'
    exact ⟨x,y,(r x hi hk).mpr ⟨_,hf,B.coding B.nat g⟩⟩) (by
    intro j hj p p' l t
    obtain ⟨i,hi,k,hk,rfl⟩ := mem_prod.mp hj
    obtain ⟨F,hF,w,a⟩ := (r p hi hk).mp t
    exact (r p' hi hk).mpr ⟨F,hF,fun _ u b => w _ u (choices_mono P Q l b),a⟩)
  exact ⟨p,hp,l,fun i hi k hk => B.decode_width (m p hi hk) B.nat B.natInfinite.1.1
    ((r p hi hk).mp (e _ (pair_mem_prod.mpr ⟨hi,hk⟩)))⟩

end IU1634.Internal
