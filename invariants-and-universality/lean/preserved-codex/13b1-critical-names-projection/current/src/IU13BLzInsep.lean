import IU13BLzContinuity

/-! Separating Borel sets can be selected and joined internally. -/
namespace IU13B.ModelBT.Line.Lz
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {X b A B E F c : M.obj}

def Miss (M : ZFCModel.{u}) (U V : M.obj) : Prop := ∀ x, M.mem x U → ¬M.mem x V

def Apart (M : ZFCModel.{u}) (b A B : M.obj) : Prop :=
  ∃ W, M.mem W b ∧ M.sub A W ∧ Miss M B W

theorem def_apart (M : ZFCModel.{u}) (b A B : Nat) :
    M.D (fun s => Apart M (s b) (s A) (s B)) := by unfold Apart Miss; int16410

theorem apart_swap (s : SigmaOn M X b) (h : M.sub B X) (a : Apart M b A B) : Apart M b B A := by
  obtain ⟨U,m,f,g⟩ := a
  obtain ⟨V,n,v⟩ := s.compl _ m
  exact ⟨V,n,fun x hx => (v _).mpr ⟨h _ hx,g _ hx⟩,fun x hx y => ((v x).mp y).2 (f _ hx)⟩

theorem no_empty (s : SigmaOn M X b) (k : ¬Apart M b A B) : ∃ x, M.mem x A :=
  Classical.byContradiction fun bad => k ⟨M.empty,s.empty,fun x m => (bad ⟨x,m⟩).elim,
    fun _ _ => M.laws.empty_spec _⟩

theorem sum_borel (s : SigmaOn M X b) (a : M.mem A b) (d : M.mem B b) :
    ∃ W, M.mem W b ∧ ∀ x, M.mem x W ↔ M.mem x A ∨ M.mem x B := by
  obtain ⟨i,hi,onto⟩ := onto_of_small (small_pair (M := M) A B)
    ⟨A,(M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
  have st (z) (m : M.mem z (M.pair A B)) : M.mem z b :=
    ((M.laws.pair_spec _ _ _).mp m).elim (fun e => e.symm ▸ a) fun e => e.symm ▸ d
  obtain ⟨W,w,u⟩ := s.union i ⟨hi.1,fun _ m => ⟨st _ (hi.2 _ m).1,(hi.2 _ m).2⟩⟩
  refine ⟨W,w,fun x => (u _).trans ?_⟩
  constructor
  · rintro ⟨j,hj,g⟩
    rcases (M.laws.pair_spec _ _ _).mp (hi.2 _ hj).1 with e|e
    · exact .inl (e ▸ g)
    · exact .inr (e ▸ g)
  · rintro (m|m)
    · obtain ⟨j,hj,g⟩ := onto A ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
      exact ⟨_,hj,g.symm ▸ m⟩
    · obtain ⟨j,hj,g⟩ := onto B ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
      exact ⟨_,hj,g.symm ▸ m⟩

theorem refine_left (s : SigmaOn M X b) (a : M.sub A X) (k : ¬Apart M b A B)
    (v : Cover M M.omega X c) :
    ∃ E, M.sub E A ∧ (∃ V, M.mem V c ∧ M.sub E V) ∧ ¬ Apart M b E B := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨r,h⟩ := M.relate c b (push A (M.env B)) (fun p =>
    (∀ x, M.mem x (p 2) → M.mem x (p 0) → M.mem x (p 1)) ∧
    ∀ x, M.mem x (p 3) → ¬M.mem x (p 1)) (by int16410)
  change M.Rel c b r (fun V W => (∀ x, M.mem x A → M.mem x V → M.mem x W) ∧ Miss M B W) at h
  obtain ⟨f,hf,u⟩ := select h fun V hv => by
    obtain ⟨D,d⟩ := M.cut A (M.env V) (fun p => M.mem (p 0) (p 1)) (by int16410)
    have sep : Apart M b D B :=
      Classical.byContradiction fun n => bad ⟨D,fun _ m => ((d _).mp m).1,
        ⟨V,hv,fun _ m => ((d _).mp m).2⟩,n⟩
    obtain ⟨W,w,l,j⟩ := sep
    exact ⟨W,w,fun x m i => l _ ((d _).mpr ⟨m,i⟩),j⟩
  obtain ⟨x,hx⟩ := no_empty s k
  obtain ⟨j,hj,o⟩ := onto_of_small v.1 (by
    obtain ⟨V,m,_⟩ := v.2.2 _ (a _ hx)
    exact ⟨V,m⟩)
  obtain ⟨R,H⟩ := M.relate M.omega b (push j (M.env f))
    (fun p => ∃ V, M.atPair (p 2) (p 0) V ∧ M.atPair (p 3) V (p 1)) (by int16410)
  obtain ⟨g,hg,Q⟩ := select H fun i hi =>
    ⟨_,(hf.2 _ (hj.2 _ hi).1).1,_,(hj.2 _ hi).2,(hf.2 _ (hj.2 _ hi).1).2⟩
  have eq (i) (m : M.mem i M.omega) : M.app g i = M.app f (M.app j i) := by
    obtain ⟨V,p,q⟩ := Q i m
    have e : M.app j i = V := map_at hj p
    rw [e]
    exact (map_at hf q).symm
  obtain ⟨W,m,w⟩ := s.union g hg
  refine k ⟨W,m,?_,?_⟩
  · intro z hz
    obtain ⟨V,l,t⟩ := v.2.2 _ (a _ hz)
    obtain ⟨i,hi,e⟩ := o _ l
    apply (w z).mpr
    refine ⟨i,hi,?_⟩
    rw [eq _ hi,e]
    exact (u _ l).1 z hz t
  · intro z hz r'
    obtain ⟨i,hi,p⟩ := (w _).mp r'
    rw [eq _ hi] at p
    exact (u _ (hj.2 _ hi).1).2 z hz p

theorem refine_pair (s : SigmaOn M X b) (a : M.sub A X) (d : M.sub B X)
    (k : ¬Apart M b A B) (v : Cover M M.omega X c) :
    ∃ E F, M.sub E A ∧ M.sub F B ∧ (∃ V, M.mem V c ∧ M.sub E V) ∧
      (∃ W, M.mem W c ∧ M.sub F W) ∧ ¬ Apart M b E F := by
  obtain ⟨U,l,m,n⟩ := refine_left s a k v
  have h : M.sub U X := fun _ x => a _ (l _ x)
  obtain ⟨V,r,j,e⟩ := refine_left s d (fun w => n (apart_swap s h w)) v
  exact ⟨U,V,l,r,m,j,fun w => e (apart_swap s (fun _ x => d _ (r _ x)) w)⟩

end IU13B.ModelBT.Line.Lz
