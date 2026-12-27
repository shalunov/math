import RandomInput824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
variable {C Q V S p c : M.obj}
/-- Boolean satisfaction by a play name on a positive condition, defined
solely using the Boolean equations for the two-input payoff. -/
def possible (Q V p S : M.obj) :=
  ∃ T q, M.Map T M.omega Q ∧ condition M q ∧ forcesTest h Q V p T S q

def selectsOn (M : Sets.{u}) (P : M.obj → M.obj → Prop) :=
  ∃ q f, condition M q ∧ codedMap M f ∧ ∀ x, real M x → event M q x → P (M.app f x) x

include h
theorem selection_iff (z : choice M) (d : ∀ D, ∃ E, wellOrder M D E)
    (t : classes M C Q V) (cp : code M p) (b : randomName M Q S) :
    possible h Q V p S ↔ selectsOn M (I M p) := by
  constructor
  · rintro ⟨T,q,a,r,f⟩
    obtain ⟨_,_,g,_,_,_,_,_,_,u,_⟩ := read_name h z d t a
    have m := (random_test h z d t cp u b r.1).mp f
    obtain ⟨y,v,e⟩ := b
    obtain ⟨s,l,k⟩ := pullback h cp u.2.1 v.2.1
    have w (x) (rx : real M x) : event M s x ↔ I M p (M.app g x) x := by
      have j := k x rx _ h.zero_nat
      rw [e x rx] at j
      exact j
    obtain ⟨j,c,o⟩ := event_and h r.1 l
    refine ⟨j,g,⟨c,?_⟩,u.2.1,fun x rx t' => (w x rx).mp ((o _ rx).mp t').2⟩
    intro ne
    apply r.2
    refine null_sub (null_union h z ne m) ?_
    intro x rx a'
    by_cases p' : I M p (M.app g x) x
    · exact .inl ((o x rx).mpr ⟨a',(w _ rx).mpr p'⟩)
    · exact .inr ⟨a',p'⟩
  · rintro ⟨q,f,r,m,s⟩
    obtain ⟨T,a⟩ := name_of_read h z d t m
    exact ⟨T,q,a.1,r,(random_test h z d t cp a b r.1).mpr (ae_of h s)⟩

theorem stable_selection (z : choice M) (d : ∀ D, ∃ E, wellOrder M D E)
    (t : classes M C Q V) (cp : code M p) (b : randomName M Q S)
    {T f g : M.obj} (a : namesReal M Q T f) (m : namesReal M Q T g)
    (P : M.obj → M.obj → M.obj → Prop)
    (v : ∀ x r, real M x → real M r → (I M p x r ↔ P x r (M.app f r))) :
    possible h Q V p S ↔ selectsOn M (fun x r => P x r (M.app g r)) := by
  rw [selection_iff h z d t cp b]
  have ne := simultaneous_agreement h z d t a m
  obtain ⟨u,c,e⟩ := a.2.1.2
  obtain ⟨v',c',e'⟩ := m.2.1.2
  have x := given h c
  have y := given h c'
  have r := conj h (disj h x (complement h y)) (disj h y (complement h x))
  obtain ⟨o,co,j⟩ := as_event h (P := fun r => M.app f r = M.app g r)
    (every h r (all_rel h)) (by
      intro r' rr
      change (∀ i : O M, True → ((eval M u r' r' i.val ∨ ¬eval M v' r' r' i.val) ∧
        (eval M v' r' r' i.val ∨ ¬eval M u r' r' i.val))) ↔ _
      constructor
      · intro l'
        refine h.bit_ext (Word.image a.2.1.1 rr) (Word.image m.2.1.1 rr) ?_
        intro i ni
        rw [e r' i rr ni,e' r' i rr ni]
        have u' := l' ⟨i,ni⟩ trivial
        exact ⟨fun h' => u'.2.resolve_right (fun n => n h'),fun h' => u'.1.resolve_right (fun n => n h')⟩
      · intro l' i _
        rw [← e _ _ rr i.property,← e' _ _ rr i.property,l']
        exact ⟨Classical.em _,Classical.em _⟩)
  have cut {Y Z : M.obj → M.obj → Prop}
      (k : ∀ i r, real M i → real M r → M.app f r = M.app g r → Y i r → Z i r) :
      selectsOn M Y → selectsOn M Z := by
    rintro ⟨q,l',q',a',v''⟩
    obtain ⟨p',b',d'⟩ := event_and h q'.1 co
    refine ⟨p',l',⟨b',?_⟩,a',?_⟩
    · intro n
      apply q'.2
      refine null_sub (null_union h z n ne) ?_
      intro i ri b''
      by_cases m' : M.app f i = M.app g i
      · exact .inl ((d' _ ri).mpr ⟨b'',(j _ ri).mpr m'⟩)
      · exact .inr m'
    · intro i ri b''
      obtain ⟨l₁,l₂⟩ := (d' _ ri).mp b''
      exact k _ _ (Word.image a'.1 ri) ri ((j _ ri).mp l₂) (v'' i ri l₁)
  exact ⟨cut fun _ _ ri rr eq h' => eq ▸ (v _ _ ri rr).mp h',
    cut fun _ _ ri rr eq h' => (v _ _ ri rr).mpr (eq.symm ▸ h')⟩
end Brief824.Degree
