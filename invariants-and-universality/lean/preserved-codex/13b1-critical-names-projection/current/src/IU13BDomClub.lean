import IU13B1RegularSmall
import IU13B1Press

/-! The ground closure-point club at an arbitrary inaccessible, using
the model's own recursion on omega and its internal cofinality. -/
namespace IU13B1.Dom
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B1.Large IU13B1.Reflection
universe u
variable {M : ZFCModel.{u}} {δ B x b c u : M.obj}

theorem above_both (h : Inaccessible M δ) (hb : M.mem b δ) (hc : M.mem c δ) :
    ∃ y, M.mem y δ ∧ M.mem b y ∧ M.mem c y := by
  have t : M.InfiniteCard δ := ⟨h.1,.inr h.2.1⟩
  rcases h.1.1.2.2 _ _ hb hc with e|e|e
  · obtain ⟨y,p,q⟩ := larger t hc
    exact ⟨y,p,e.symm ▸ q,q⟩
  · obtain ⟨y,p,q⟩ := larger t hc
    exact ⟨y,p,h.1.1.2.1 _ p _ q _ e,q⟩
  · obtain ⟨y,p,q⟩ := larger t hb
    exact ⟨y,p,q,h.1.1.2.1 _ p _ q _ e⟩

theorem next_bound (h : Inaccessible M δ) (m : M.Map B δ δ) :
    ∃ f, M.Map f δ δ ∧ ∀ i, M.mem i δ → M.mem i (M.app f i) ∧
      ∀ z y, M.mem z i → M.atPair B z y → M.mem y (M.app f i) := by
  obtain ⟨T,t⟩ := M.relate δ δ (M.env B)
    (fun s => M.mem (s 0) (s 1) ∧ ∀ z y, M.mem z (s 0) →
      M.atPair (s 2) z y → M.mem y (s 1)) (by int16410)
  change M.Rel δ δ T (fun i x => M.mem i x ∧
    ∀ z y, M.mem z i → M.atPair B z y → M.mem y x) at t
  apply select t
  intro i hi
  obtain ⟨R,r⟩ := M.relate i δ (M.env B) (fun s => M.atPair (s 2) (s 0) (s 1)) (by int16410)
  change M.Rel i δ R (M.atPair B) at r
  obtain ⟨w,s,v⟩ := select r (fun z hz => ⟨_,m.2 _ (h.1.1.1 _ hi _ hz)⟩)
  obtain ⟨a,ha,l⟩ := small_bound h ⟨_,hi,M.refl_bound _⟩ s
  obtain ⟨y,hy,iy,ay⟩ := above_both h hi ha
  refine ⟨y,hy,iy,?_⟩
  intro z b hz p
  rw [← map_at m p,map_at m (v _ hz)]
  exact h.1.1.2.1 _ hy _ ay _ (l _ hz)

/-- Least strict upper bound of the entire internal sequence, including
nonstandard entries. No external countability of any ordinal is used. -/
theorem first_bound (h : Inaccessible M δ) (m : M.Map u M.omega δ) :
    ∃ a, M.mem a δ ∧ (∀ i, M.mem i M.omega → M.mem (M.app u i) a) ∧
      ∀ z, M.mem z a → ∃ i, M.mem i M.omega ∧ (z = M.app u i ∨ M.mem z (M.app u i)) := by
  obtain ⟨b,hb,l⟩ := small_bound h ⟨_,h.2.1,M.refl_bound _⟩ m
  obtain ⟨T,t⟩ := M.cut δ (M.env u)
    (fun s => ∀ i y, M.atPair (s 1) i y → M.mem y (s 0)) (by int16410)
  change ∀ a, M.mem a T ↔ M.mem a δ ∧ ∀ i y, M.atPair u i y → M.mem y a at t
  have bt : M.mem b T := (t _).mpr ⟨hb,fun i y p => map_at m p ▸ l i (pair_domain m p).1⟩
  obtain ⟨a,ha,v⟩ := M.laws.foundation T (nonempty_set bt)
  obtain ⟨ad,d⟩ := (t _).mp ha
  refine ⟨a,ad,fun i hi => d _ _ (m.2 _ hi).2,?_⟩
  intro z hz
  apply Classical.byContradiction
  intro no
  have zd := h.1.1.1 _ ad _ hz
  refine v _ hz ((t _).mpr ⟨zd,?_⟩)
  intro i w p
  obtain ⟨hi,hd⟩ := pair_domain m p
  have q : ¬ (z = w ∨ M.mem z w) := fun r => no ⟨i,hi,(map_at m p).symm ▸ r⟩
  rcases h.1.1.2.2 _ _ zd hd with r|r|r
  · exact (q (.inl r)).elim
  · exact (q (.inr r)).elim
  · exact r

theorem cofinal_closed (h : Inaccessible M δ) (m : M.Map B δ δ) (hx : M.mem x δ) :
    ∃ a, M.mem a δ ∧ M.mem x a ∧ accum M δ a ∧ closedUnder M B a := by
  obtain ⟨f,hf,step⟩ := next_bound h m
  obtain ⟨u,hu,t⟩ := M.iterate hf hx
  obtain ⟨a,ha,v,l⟩ := first_bound h hu
  have xa := v _ M.laws.infinity.1.1
  rw [map_at hu t.1] at xa
  have hit (z) (hz : M.mem z a) : ∃ i, M.mem i M.omega ∧ M.mem z (M.app u i) := by
    obtain ⟨i,hi,p|p⟩ := l z hz
    · refine ⟨_,M.laws.infinity.1.2 _ hi,?_⟩
      rw [M.run_eval hf hu t _ hi,p]
      exact (step _ (hu.2 _ hi).1).1
    · exact ⟨i,hi,p⟩
  refine ⟨a,ha,xa,⟨⟨x,xa⟩,?_⟩,?_⟩
  · intro z hz
    obtain ⟨i,hi,w⟩ := hit z hz
    exact ⟨_,(hu.2 _ hi).1,v _ hi,w⟩
  · intro z y hz p
    obtain ⟨i,hi,w⟩ := hit z hz
    have d := v _ (M.laws.infinity.1.2 _ hi)
    rw [M.run_eval hf hu t _ hi] at d
    exact h.1.1.2.1 _ ha _ d _ ((step _ (hu.2 _ hi).1).2 _ _ w p)

/-- The entire tail of limit closure points is a single ground club.
The parameter b may be chosen above the size of the presentation. -/
theorem ground_club (h : Inaccessible M δ) (m : M.Map B δ δ) (hb : M.mem b δ) :
    ∃ C, clubAt M δ C ∧ ∀ a, M.mem a C ↔
      M.mem a δ ∧ M.mem b a ∧ accum M δ a ∧ closedUnder M B a := by
  obtain ⟨C,r⟩ := M.cut δ (push b (push δ (M.env B)))
    (fun s => M.mem (s 1) (s 0) ∧ accum M (s 2) (s 0) ∧ closedUnder M (s 3) (s 0))
    (by unfold accum closedUnder; int16410)
  change ∀ a, M.mem a C ↔ M.mem a δ ∧ M.mem b a ∧ accum M δ a ∧ closedUnder M B a at r
  refine ⟨C,⟨fun _ q => ((r _).mp q).1,?_,?_⟩,r⟩
  · intro z hz
    obtain ⟨y,hy,by₀,zy⟩ := above_both h hb hz
    obtain ⟨a,ha,ya,d,l⟩ := cofinal_closed h m hy
    have low := h.1.1.2.1 _ ha _ ya
    exact ⟨a,(r _).mpr ⟨ha,low _ by₀,d,l⟩,low _ zy⟩
  · intro a ha d
    obtain ⟨z,hz⟩ := d.1
    obtain ⟨y,hy,ya,_⟩ := d.2 _ hz
    refine (r _).mpr ⟨ha,h.1.1.2.1 _ ha _ ya _ ((r _).mp hy).2.1,⟨d.1,?_⟩,?_⟩
    · intro u hu
      obtain ⟨v,hv,p,q⟩ := d.2 _ hu
      exact ⟨v,((r _).mp hv).1,p,q⟩
    · intro u t hu p
      obtain ⟨v,hv,q,w⟩ := d.2 _ hu
      exact h.1.1.2.1 _ ha _ q _ (((r _).mp hv).2.2.2 _ _ w p)

end IU13B1.Dom
