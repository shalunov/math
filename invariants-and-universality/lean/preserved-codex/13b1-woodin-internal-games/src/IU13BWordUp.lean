import IU13BWordUpMaps

/-! Short words are absolute, including words of nonstandard length.
The induction takes place in the receiving membership model itself. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M E : ZFCModel.{0}} {F f n k y : M.obj}

theorem extend_word (m : M.Map f n M.omega) (hy : M.mem y M.omega) :
    ∃ h, M.Map h (M.succ n) M.omega ∧ M.sub f h ∧ M.atPair h n y := by
  obtain ⟨h,r⟩ := M.relate (M.succ n) M.omega (push f (push n (M.env y)))
    (fun s => M.atPair (s 2) (s 0) (s 1) ∨ (s 0 = s 3 ∧ s 1 = s 4)) (by int16410)
  change M.Rel (M.succ n) M.omega h (fun i z => M.atPair f i z ∨ i = n ∧ z = y) at r
  have mh : M.Map h (M.succ n) M.omega := by
    refine (r.map ?_).1
    intro i hi
    rcases (M.mem_succ _ _).mp hi with l|rfl
    · refine ⟨_,(m.2 _ l).1,.inl (m.2 _ l).2,?_⟩
      rintro z _ (p|⟨rfl,_⟩)
      · exact (map_at m p).symm
      · exact (not_self M _ l).elim
    · refine ⟨_,hy,.inr ⟨rfl,rfl⟩,?_⟩
      rintro z _ (p|⟨_,t⟩)
      · exact (not_self M _ (pair_domain m p).1).elim
      · exact t
  refine ⟨h,mh,?_,(r.2 _ _ ((M.mem_succ _ _).mpr (.inr rfl)) hy).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := m.1 _ hz
  exact (r.2 _ _ ((M.mem_succ _ _).mpr (.inl hi)) (m.2 _ hi).1).mpr (.inl hz)

theorem word_domain (m : M.Map f n M.omega) (l : M.Map f k M.omega) : n = k :=
  M.laws.ext _ _ fun _ => ⟨fun t => (pair_domain l (m.2 _ t).2).1,
    fun t => (pair_domain m (l.2 _ t).2).1⟩

variable (e : Inclusion M E)

theorem word_map_image (m : M.Map f n M.omega) :
    E.Map (e.j f) (e.j n) E.omega := by
  rw [← e.natural]
  exact map_image e m

theorem word_step (w : words M F) (hn : M.mem n M.omega)
    (ih : ∀ g, E.Map g (e.j n) E.omega → E.mem g (e.j F))
    (t : E.obj) (m : E.Map t (E.succ (e.j n)) E.omega) : E.mem t (e.j F) := by
  obtain ⟨g,l,s⟩ := restrict_map m (show E.sub (e.j n) (E.succ (e.j n)) from
    fun i hi => (E.mem_succ _ _).mpr (.inl hi))
  obtain ⟨f,hf,rfl⟩ := (e.members _ _).mp (ih _ l)
  obtain ⟨k,_,r⟩ := (w _).mp hf
  obtain rfl := e.inj _ _ (word_domain l (word_map_image e r))
  have p := m.2 _ ((E.mem_succ (e.j n) (e.j n)).mpr (.inr rfl))
  have z := p.1
  rw [← e.natural] at z
  obtain ⟨y,hy,eq⟩ := (e.members _ _).mp z
  obtain ⟨h,mh,sb,last⟩ := extend_word r hy
  have u := word_map_image e mh
  rw [e.succ] at u
  have q : e.j h = t := by
    apply map_eq u m
    intro i hi
    rcases (E.mem_succ _ _).mp hi with hi|rfl
    · have a := (l.2 _ hi).2
      exact (map_at u (IU13B1.Large.sub_image e sb _ a)).trans (map_at m (s _ a)).symm
    · exact (map_at u ((e.graph _ _ _).mpr last)).trans eq
  rw [← q]
  exact (e.mem _ _).mpr ((w _).mpr ⟨_,M.laws.infinity.1.2 _ hn,mh⟩)

theorem words_image (w : words M F) : words E (e.j F) := by
  have allwords : ∀ n, E.mem n E.omega → ∀ g, E.Map g n E.omega → E.mem g (e.j F) := by
    refine E.induct (push E.omega (E.env (e.j F)))
      (fun s => ∀ g, E.Map g (s 0) (s 1) → E.mem g (s 2)) (by sets16410) ?_ ?_
    · intro g m
      change E.Map g E.empty E.omega at m
      have empty : M.Map M.empty M.empty M.omega :=
        ⟨fun _ h => (M.laws.empty_spec _ h).elim,fun _ h => (M.laws.empty_spec _ h).elim⟩
      have h := word_map_image e empty
      rw [e.zero] at h
      have eq : g = E.empty := map_eq m h (fun _ v => (E.laws.empty_spec _ v).elim)
      rw [eq,← e.zero]
      exact (e.mem _ _).mpr ((w _).mpr ⟨_,M.laws.infinity.1.1,empty⟩)
    · intro i hi ih
      rw [← e.natural] at hi
      obtain ⟨n,hn,rfl⟩ := (e.members _ _).mp hi
      exact word_step e w hn ih
  intro g
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := (e.members _ _).mp h
    obtain ⟨n,hn,m⟩ := (w _).mp hf
    exact ⟨e.j n,by rw [← e.natural]; exact (e.mem _ _).mpr hn,word_map_image e m⟩
  · rintro ⟨n,hn,m⟩
    exact allwords n hn g m

end IU13B.ModelBT.Wadge.Projective
