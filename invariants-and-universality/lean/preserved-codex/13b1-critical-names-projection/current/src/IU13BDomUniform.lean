import IU13BDomAntichain
import IU13B1MeasureRows

/-! Interpret the same antichain family in every generic quotient. No
condition forcing totality is part of the input or selected in advance. -/
namespace IU13B1.Dom
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B1.Large IU13B1.Reflection IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ D i q y τ : M.obj}

theorem order_on : OrderOn M A.carrier A.edges := by
  refine ⟨fun p hp => (A.edge _ _).mpr (self ((A.valid _).mp hp)),?_⟩
  intro p r s _ _ _ h k
  exact (A.edge _ _).mpr (((A.edge _ _).mp h).trans ((A.edge _ _).mp k))

include g in
theorem meets_ground : Meets M A.carrier A.edges (fun p => p ∈ G) := by
  refine ⟨fun p hp => (A.valid p).mpr (g.valid _ hp),g.nonempty,?_,?_,?_⟩
  · intro p q hp _ h
    exact g.weaker p hp q ((A.edge _ _).mp h)
  · intro p q hp hq
    obtain ⟨r,hr,u,v⟩ := g.directed p hp q hq
    exact ⟨r,hr,(A.edge _ _).mpr u,(A.edge _ _).mpr v⟩
  · intro U h
    obtain ⟨p,hp,u|miss⟩ := g.ground U
    · exact ⟨p,u,hp⟩
    obtain ⟨q,hq,l⟩ := h.2 _ ((A.valid p).mpr (g.valid _ hp))
    exact (miss q ((A.edge _ _).mp l) hq).elim

theorem decision_value (m : (extension A g).Map (g.name τ) (check A g δ) (check A g δ))
    (hi : M.mem i δ) (hq : q ∈ G)
    (row : ∀ x, M.mem x δ →
      ((extension A g).atPair (g.name τ) (check A g i) (check A g x) ↔
        ∃ p ∈ G, M.atPair D (M.ordered i p) x))
    (d : decision M δ A.carrier A.edges D i q y) :
    (extension A g).app (g.name τ) (check A g i) = check A g y := by
  have hit (z) (h : offers M δ A.carrier A.edges D i q z) :
      (extension A g).app (g.name τ) (check A g i) = check A g z := by
    obtain ⟨hz,p,v,_,l,rfl,u⟩ := h
    exact map_at m ((row z hz).mpr ⟨_,g.weaker _ hq _ ((A.edge _ _).mp l),u⟩)
  rcases d with missing|⟨z,t,hz,ht,e⟩|v
  · obtain ⟨hy,a⟩ := m.2 (check A g i) ((old_iff A g _ _).mpr hi)
    obtain ⟨x,hx,b⟩ := (old_members A g δ ((extension A g).app (g.name τ) (check A g i))).mp hy
    rw [← b] at a
    obtain ⟨p,hp,u⟩ := (row x hx).mp a
    obtain ⟨r,hr,rq,rp⟩ := g.directed _ hq _ hp
    exact (missing r x ((A.valid _).mpr (g.valid _ hr)) ((A.edge _ _).mpr rq)
      ⟨hx,p,_,(A.valid _).mpr (g.valid _ hp),(A.edge _ _).mpr rp,rfl,u⟩).elim
  · exact (e (check_injective A g ((hit z hz).symm.trans (hit t ht)))).elim
  · exact hit _ v.1

def dominates (A : Presentation P) (δ τ B : M.obj) :=
  ∀ (G : Set M.obj) (g : Generic P G),
    (extension A g).Map (g.name τ) (check A g δ) (check A g δ) →
      ∀ i, M.mem i δ →
        (extension A g).mem ((extension A g).app (g.name τ) (check A g i)) (check A g (M.app B i))

/-- The entire decision table H, its supporting ground relation and the
pointwise strict bound B are simultaneous across all extensions. -/
theorem uniform_decisions (h : Inaccessible M δ) (s : Small M δ A.carrier) (τ : M.obj) :
    ∃ I D H B, M.Product δ A.carrier I ∧
      M.Rel I δ D (MeasureRows.Positive M A.carrier A.edges τ) ∧
      (∀ (G : Set M.obj) (g : Generic P G) i, M.mem i δ → ∀ x, M.mem x δ →
        ((extension A g).atPair (g.name τ) (check A g i) (check A g x) ↔
          ∃ p ∈ G, M.atPair D (M.ordered i p) x)) ∧
      M.Map H δ (M.power A.carrier) ∧ M.Map B δ δ ∧
      (∀ i, M.mem i δ → Row M δ A.carrier A.edges D i (M.app H i) ∧
        ∀ q, M.mem q (M.app H i) →
          ∃ y, M.mem y (M.app B i) ∧ decision M δ A.carrier A.edges D i q y) ∧
      dominates A δ τ B := by
  obtain ⟨I,l,R,r,t⟩ := MeasureRows.named_rows A τ δ δ
  obtain ⟨H,B,m,b,u⟩ := row_bounds (order_on A) h s R
  refine ⟨I,R,H,B,l,r,t,m,b,u,?_⟩
  intro G g f i hi
  obtain ⟨r,p⟩ := u i hi
  obtain ⟨q,hq,d⟩ := r.meet _ (meets_ground A g)
  obtain ⟨y,hy,v⟩ := p q d
  rw [decision_value A g f hi hq (t G g i hi) v]
  exact (old_iff A g _ _).mpr hy

theorem ground_domination (h : Inaccessible M δ) (s : Small M δ A.carrier) (τ : M.obj) :
    ∃ B, M.Map B δ δ ∧ dominates A δ τ B := by
  obtain ⟨_,_,_,B,_,_,_,_,b,_,t⟩ := uniform_decisions A h s τ
  exact ⟨B,b,t⟩

end IU13B1.Dom
