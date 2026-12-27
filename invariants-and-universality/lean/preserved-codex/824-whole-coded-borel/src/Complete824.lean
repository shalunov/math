import BallSelect824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410
namespace Brief824.Degree
open Relative Game Indexed Approx
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {C Q V S T p f W E d q : M.obj}

variable {A a : M.obj}
def familySup (M : Sets.{u}) (Q A X : M.obj) :=
  M.mem X Q ∧ (∀ Y, M.mem Y A → belowClass M Y X) ∧
    ∀ Z, M.mem Z Q → (∀ Y, M.mem Y A → belowClass M Y Z) → belowClass M X Z

include h
theorem event_family_sup (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (b : M.mem a A) (u : ∀ p, M.mem p A → code M p) :
    ∃ R p, events M R ∧ (∀ j, nat M j → M.mem (M.app R j) A) ∧
      code M p ∧ (∀ x, real M x → (event M p x ↔ ∃ i, nat M i ∧ event M (M.app R i) x)) ∧
      (∀ q, M.mem q A → aeLe M (event M q) (event M p)) ∧
      ∀ q, code M q → (∀ i, nat M i → aeLe M (event M (M.app R i)) (event M q)) →
        aeLe M (event M p) (event M q) := by
  obtain ⟨R,r,y,t⟩ := dense_rows h z wo b u
  obtain ⟨p,c,e⟩ := event_sup h r
  refine ⟨R,p,r,y,c,e,?_,fun _ l v =>
    ae_trans h z (ae_of h fun _ rx => (e _ rx).mp) (sigma_bound h z wo r l v)⟩
  intro q m k nk
  obtain ⟨i,ni,U,v,d⟩ := t _ m _ nk
  exact ⟨U,v,fun _ rx s => d _ rx fun a' => s.2 ((e _ rx).mpr ⟨i,ni,a'.mp s.1⟩)⟩

theorem class_repr (t : classes M C Q V) (a : M.mem p Q) :
    ∃ r, code M r ∧ M.app V r = p := by
  obtain ⟨r,c,v⟩ := (t.2.2.2 _).mp a
  exact ⟨r,c,value_unique h (t.2.2.1 _ c) v⟩

theorem complete_nonempty (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (t : classes M C Q V) (s : M.sub A Q) (b : M.mem a A) :
    ∃ R p, events M R ∧ (∀ j, nat M j → M.mem (M.app V (M.app R j)) A) ∧
      code M p ∧ (∀ x, real M x → (event M p x ↔ ∃ i, nat M i ∧ event M (M.app R i) x)) ∧
      familySup M Q A (M.app V p) := by
  have u (x) (r : M.mem x (M.sUnion A)) : code M x ∧ M.mem (M.app V x) A := by
    obtain ⟨y,l,m⟩ := (h.union_spec ..).mp r
    obtain ⟨c,d⟩ := class_member h z t (s _ l) m
    exact ⟨c,d.symm ▸ l⟩
  have v (p) (cp : code M p) (m : M.mem (M.app V p) A) : M.mem p (M.sUnion A) :=
    (h.union_spec ..).mpr ⟨_,m,self_class h cp (t.2.2.1 _ cp)⟩
  obtain ⟨a',c',eq⟩ := class_repr h t (s _ b)
  obtain ⟨R,p,r,y,c,e,l,w⟩ := event_family_sup h z wo (v _ c' (eq.symm ▸ b)) (fun _ m => (u _ m).1)
  have m := fun j nj => (u _ (y j nj)).2
  refine ⟨R,p,r,m,c,e,(t.2.1.2 _ ((t.1 _).mpr c)).1,?_,?_⟩
  · intro X d
    obtain ⟨q,g,rfl⟩ := class_repr h t (s _ d)
    exact (quotient_le h z t g c).mpr (l _ (v _ g d))
  · intro Z q g
    obtain ⟨q',j,rfl⟩ := class_repr h t q
    exact (quotient_le h z t c j).mpr (w _ j (fun i ni =>
      (quotient_le h z t (r.2 _ ni) j).mp (g _ (m _ ni))))

theorem complete_probability (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (t : classes M C Q V) (s : M.sub A Q) : ∃ X, familySup M Q A X := by
  by_cases b : ∃ a, M.mem a A
  · obtain ⟨a,m⟩ := b
    obtain ⟨_,_,_,_,_,_,g⟩ := complete_nonempty h z wo t s m
    exact ⟨_,g⟩
  obtain ⟨p,c,e⟩ := bottom h
  refine ⟨_,(t.2.1.2 _ ((t.1 _).mpr c)).1,fun x m => False.elim (b ⟨x,m⟩),?_⟩
  intro Y d _
  obtain ⟨q,l,rfl⟩ := class_repr h t d
  exact (quotient_le h z t c l).mpr (ae_of h fun _ rx v => False.elim (e _ rx v))
end Brief824.Degree
