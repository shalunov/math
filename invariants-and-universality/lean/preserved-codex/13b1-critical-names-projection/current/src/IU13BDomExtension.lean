import IU13BDomClub
import IU13BDomUniform

/-! One ground club of closure points for a name works simultaneously in
every quotient in which the interpreted name is a function on δ. -/
namespace IU13B1.Dom
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B1.Large IU13B1.Reflection IU11121.Forcing IU11121.Extension

theorem club_image {M E : ZFCModel.{0}} (e : Inclusion M E) {δ C : M.obj}
    (c : clubAt M δ C) : clubAt E (e.j δ) (e.j C) := by
  refine ⟨sub_image e c.1,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (e.members _ _).mp hx
    obtain ⟨y,hy,u⟩ := c.2.1 _ hi
    exact ⟨e.j y,(e.mem _ _).mpr hy,(e.mem _ _).mpr u⟩
  · intro a ha w
    obtain ⟨b,hb,rfl⟩ := (e.members _ _).mp ha
    obtain ⟨x,hx⟩ := w.1
    obtain ⟨i,hi,_⟩ := (e.members _ _).mp hx
    refine (e.mem _ _).mpr (c.2.2 b hb ⟨⟨i,hi⟩,?_⟩)
    intro z hz
    obtain ⟨v,hv,t,p⟩ := w.2 _ ((e.mem _ _).mpr hz)
    obtain ⟨y,hy,rfl⟩ := (e.members _ _).mp hv
    exact ⟨y,hy,(e.mem _ _).mp t,(e.mem _ _).mp p⟩

variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ B C b κ τ : M.obj}

theorem closed_image (o : M.Ordinal δ) (d : dominates A δ τ B)
    (m : (extension A g).Map (g.name τ) (check A g δ) (check A g δ))
    (hκ : M.mem κ δ) (v : closedUnder M B κ) (u : M.Map B δ δ) :
    closedUnder (extension A g) (g.name τ) (check A g κ) := by
  intro x y hx p
  obtain ⟨i,hi,rfl⟩ := (old_members A g κ x).mp hx
  have h := o.1 _ hκ _ hi
  have ib := v _ _ hi (u.2 _ h).2
  have l := d G g m i h
  rw [map_at m p] at l
  obtain ⟨z,hz,rfl⟩ := (old_members A g (M.app B i) y).mp l
  exact (old_iff A g _ _).mpr (o.2.1 _ hκ _ ib _ hz)

/-- The lower cutoff b can be chosen freely. Every point of the club
also lies above an internal bound on the size of the forcing carrier. -/
theorem domination_club (h : Inaccessible M δ) (s : Small M δ A.carrier)
    (τ : M.obj) (hb : M.mem b δ) :
    ∃ B C, M.Map B δ δ ∧ dominates A δ τ B ∧ clubAt M δ C ∧
      (∀ κ, M.mem κ C → M.mem b κ ∧ Small M κ A.carrier ∧ accum M δ κ ∧
        closedUnder M B κ) ∧
      ∀ (G : Set M.obj) (g : Generic P G),
        clubAt (extension A g) (check A g δ) (check A g C) ∧
        ((extension A g).Map (g.name τ) (check A g δ) (check A g δ) →
          ∀ x, (extension A g).mem x (check A g C) →
            closedUnder (extension A g) (g.name τ) x) := by
  obtain ⟨B,u,d⟩ := ground_domination A h s τ
  obtain ⟨i,hi,t⟩ := s
  obtain ⟨l,hl,bl,il⟩ := above_both h hb hi
  obtain ⟨C,c,k⟩ := ground_club h u hl
  refine ⟨B,C,u,d,c,?_,?_⟩
  · intro κ hκ
    obtain ⟨v,p,r,w⟩ := (k _).mp hκ
    have sub := h.1.1.2.1 _ v _ p
    exact ⟨sub _ bl,⟨_,sub _ il,t⟩,r,w⟩
  · intro G g
    let e : Inclusion M (extension A g) :=
      ⟨check A g,fun _ _ p => check_injective A g p,old_members A g⟩
    refine ⟨club_image e c,?_⟩
    intro m x hx
    obtain ⟨κ,hκ,rfl⟩ := (old_members A g C x).mp hx
    exact closed_image A g h.1.1 d m (c.1 _ hκ) ((k _).mp hκ).2.2.2 u

/-- The checked upper bound is an actual total function in the extension,
and the pointwise inequality quantifies over all of its internal domain. -/
theorem checked_bound (u : M.Map B δ δ) (d : dominates A δ τ B) :
    let E := extension A g
    E.Map (check A g B) (check A g δ) (check A g δ) ∧
    (E.Map (g.name τ) (check A g δ) (check A g δ) →
      ∀ x, E.mem x (check A g δ) →
        E.mem (E.app (g.name τ) x) (E.app (check A g B) x)) := by
  let E := extension A g
  have r : E.Rel (check A g δ) (check A g δ) (check A g B)
      (fun x y => ∃ i, M.mem i δ ∧ check A g i = x ∧ check A g (M.app B i) = y) := by
    refine ⟨?_,fun x y _ _ => checked_map_entries A g u x y⟩
    intro t ht
    obtain ⟨z,hz,rfl⟩ := (old_members A g B t).mp ht
    obtain ⟨i,hi,rfl⟩ := u.1 _ hz
    exact ⟨check A g i,check A g (M.app B i),(old_iff A g _ _).mpr hi,
      (old_iff A g _ _).mpr (u.2 _ hi).1,old_ordered A g i (M.app B i)⟩
  obtain ⟨v,_⟩ := r.map (fun x hx => by
    obtain ⟨i,hi,rfl⟩ := (old_members A g δ x).mp hx
    refine ⟨check A g (M.app B i),(old_iff A g _ _).mpr (u.2 _ hi).1,
      ⟨i,hi,rfl,rfl⟩,?_⟩
    rintro y _ ⟨j,_,e,rfl⟩
    rw [check_injective A g e])
  refine ⟨v,?_⟩
  intro m x hx
  obtain ⟨i,hi,rfl⟩ := (old_members A g δ x).mp hx
  have app := map_at v ((checked_map_entries A g u _ _).mpr ⟨i,hi,rfl,rfl⟩)
  change E.mem _ (E.app (check A g B) (check A g i))
  rw [app]
  exact d G g m i hi

theorem name_club (h : Inaccessible M δ) (s : Small M δ A.carrier)
    (τ : M.obj) (hb : M.mem b δ) :
    ∃ B C, M.Map B δ δ ∧ clubAt M δ C ∧
      (∀ κ, M.mem κ C → M.mem b κ ∧ Small M κ A.carrier ∧ accum M δ κ ∧
        closedUnder M B κ) ∧
      ∀ (G : Set M.obj) (g : Generic P G),
        let E := extension A g
        E.Val (filterObj A g) (check A g τ) (g.name τ) ∧
        E.Map (check A g B) (check A g δ) (check A g δ) ∧
        clubAt E (check A g δ) (check A g C) ∧
        (E.Map (g.name τ) (check A g δ) (check A g δ) →
          (∀ i, E.mem i (check A g δ) →
            E.mem (E.app (g.name τ) i) (E.app (check A g B) i)) ∧
          ∀ x, E.mem x (check A g C) → closedUnder E (g.name τ) x) := by
  obtain ⟨B,C,u,d,c,t,r⟩ := domination_club A h s τ hb
  refine ⟨B,C,u,c,t,?_⟩
  intro G g
  obtain ⟨v,z⟩ := checked_bound A g u d
  exact ⟨literal_val A g τ,v,(r G g).1,fun m => ⟨z m,(r G g).2 m⟩⟩

end IU13B1.Dom
