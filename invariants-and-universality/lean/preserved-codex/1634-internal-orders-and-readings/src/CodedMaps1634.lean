import InternalProducts1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

/- The range of a condition consists of the two von Neumann digits. -/
def one : ZFSet.{u} := {∅}
def digits : ZFSet.{u} := {∅,one}

theorem zero_digit : (∅ : ZFSet.{u}) ∈ digits := mem_pair.mpr (.inl rfl)
theorem one_digit : one.{u} ∈ digits := mem_pair.mpr (.inr rfl)
theorem zero_ne_one : (∅ : ZFSet.{u}) ≠ one := by
  intro h
  have hy : (∅ : ZFSet.{u}) ∈ one := mem_singleton.mpr rfl
  rw [← h] at hy
  exact mem_irrefl _ hy

variable {X Y D p q x y z b t : ZFSet.{u}}

theorem func_single (h : IsFunc D Y p) (hx : pair x y ∈ p) (hz : pair x z ∈ p) :
    y = z := (h.2 x (pair_mem_prod.mp (h.1 hx)).1).unique hx hz

theorem func_insert (h : IsFunc D Y p) (hx : x ∉ D) (hb : b ∈ Y) :
    IsFunc (insert x D) Y (insert (pair x b) p) := by
  refine ⟨?_,?_⟩
  · intro t ht
    rcases mem_insert_iff.mp ht with rfl|ht
    · exact pair_mem_prod.mpr ⟨mem_insert _ _,hb⟩
    obtain ⟨a,ha,c,hc,rfl⟩ := mem_prod.mp (h.1 ht)
    exact pair_mem_prod.mpr ⟨mem_insert_of_mem _ ha,hc⟩
  intro a ha
  rcases mem_insert_iff.mp ha with rfl|ha
  · refine ⟨b,mem_insert _ _,fun v hv => ?_⟩
    rcases mem_insert_iff.mp hv with e|e
    · exact (pair_inj.mp e).2
    exact (hx (pair_mem_prod.mp (h.1 e)).1).elim
  obtain ⟨d,hd,hu⟩ := h.2 a ha
  refine ⟨d,mem_insert_of_mem _ hd,fun v hv => ?_⟩
  rcases mem_insert_iff.mp hv with e|e
  · exact (hx ((pair_inj.mp e).1 ▸ ha)).elim
  exact hu v e

theorem empty_func (Y : ZFSet.{u}) : IsFunc ∅ Y ∅ :=
  ⟨fun _ h => (notMem_empty _ h).elim,fun _ h => (notMem_empty _ h).elim⟩

theorem generic_function {P : InternalForcing M} {G : Set P.Conditions}
    (g : Generic P G) (addr : P.Conditions → ZFSet.{u})
    (typed : ∀ p, ∃ d, d ⊆ X ∧ IsFunc d Y (addr p))
    (mono : ∀ p q, P.le p q → addr q ⊆ addr p)
    (total : ∀ x ∈ X, ∃ p ∈ G, ∃ b, pair x b ∈ addr p)
    (read : ∀ z, z ∈ t ↔ ∃ p ∈ G, z ∈ addr p) : IsFunc X Y t := by
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨p,_,hp⟩ := (read z).mp hz
    obtain ⟨d,hd,hf⟩ := typed p
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp (hf.1 hp)
    exact pair_mem_prod.mpr ⟨hd ha,hb⟩
  intro x hx
  obtain ⟨p,hp,b,hb⟩ := total x hx
  refine ⟨b,(read _).mpr ⟨p,hp,hb⟩,fun v hv => ?_⟩
  obtain ⟨q,hq,hv⟩ := (read _).mp hv
  obtain ⟨r,_,hrp,hrq⟩ := g.directed hp hq
  obtain ⟨d,_,hf⟩ := typed r
  exact func_single hf (mono r q hrq hv) (mono r p hrp hb)

theorem stock_in_extension (P : InternalForcing M) {G : Set P.Conditions}
    (g : Generic P G) (B : ModelsGround M) : M ⊆ extension P G := by
  intro a ha
  exact (mem_extension P G a).mpr ⟨_,checkName_mem P (B.checkFragment P) ha,
    hereditary_checkName P a,(val_checkName P G g.nonempty a).symm⟩

end IU1634.Internal
