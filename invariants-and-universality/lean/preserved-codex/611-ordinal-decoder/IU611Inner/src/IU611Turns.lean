import IU611Words

/-! The internal alternating-turn predicates are absolute, including at
nonstandard finite lengths. Every λ-history in the larger universe is
the image of an actual λ-history in the smaller one. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M N : Sets.{u}} [zm : ZF M] [zn : ZF N]
variable (j : Inclusion N M)
variable {a b c d r f i x y t s : N.obj}

variable {j} {n u : N.obj}

theorem oneUp (j : Inclusion N M) : j.up N.one = M.one := by rw [Sets.one,j.succ,j.empty];rfl

theorem twoUp (j : Inclusion N M) : j.up N.two = M.two := by rw [Sets.two,j.succ,oneUp j];rfl

theorem natSuccSub (h : N.mem n N.omega) : N.sub (N.succ n) N.omega :=
  (omegaTrans N) _ (zn.infinity.1.2 _ h)

theorem Shared.turn (h : Shared j c) (hn : N.mem n N.omega) :
    Turn M (j.up n) (j.up b) ↔ Turn N n b := by
  have ne : N.mem N.empty (N.succ n) :=
    ((omegaOrdinal N).2.2 _ _ (by exact zn.infinity.1.1) (by exact hn)).elim
      (fun e => succMem.mpr (.inr e)) (fun k => succMem.mpr (.inl (k.resolve_right (zn.empty_spec _))))
  have ns : N.mem n (N.succ n) := succMem.mpr (.inr rfl)
  have lt (i) (hi : N.mem i n) : N.mem i (N.succ n) := succMem.mpr (.inl hi)
  have ls (i) (hi : N.mem i n) : N.mem (N.succ i) (N.succ n) := by
    have sub : N.sub (N.succ i) n := by
      intro k hk
      rcases succMem.mp hk with e|rfl
      · exact (natOrdinal hn).1 _ hi _ e
      exact hi
    exact succMem.mpr (Or.symm (ordinalSub (succOrdinal (memberOrd (natOrdinal hn) hi)).1
      (natOrdinal hn) sub))
  rw [Turn,←j.succ,←twoUp j,←j.empty]
  constructor
  · rintro ⟨F,hf,l,k,m⟩
    have sm := (omegaSmall N).real h.cantor
    obtain ⟨g,hg,rfl⟩ := h.function (sm.sub (natSuccSub hn)) (sm.sub (twoSub N)) hf
    rw [j.evaluate (graph hg) ne] at l
    rw [j.evaluate (graph hg) ns] at m
    refine ⟨g,hg,j.injective l,fun i hi e => ?_,j.injective m⟩
    apply k _ (j.mem.mpr hi)
    rw [←j.succ,j.evaluate (graph hg) (lt _ hi),j.evaluate (graph hg) (ls _ hi),e]
  rintro ⟨g,hg,l,k,m⟩
  refine ⟨_,j.mapUp hg,?_,?_,?_⟩
  · rw [j.evaluate (graph hg) ne,l]
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hx
    rw [←j.succ,j.evaluate (graph hg) (lt _ hi),j.evaluate (graph hg) (ls _ hi)]
    exact fun e => k _ hi (j.injective e)
  rw [j.evaluate (graph hg) ns,m]

theorem Shared.history (h : Shared j c) (hd : RealImage N c d) (hn : N.mem n N.omega)
    {S : M.obj} (hs : M.Map S (j.up n) (j.up d)) : ∃ s, N.Map s n d ∧ j.up s = S :=
  h.function (((omegaSmall N).real h.cantor).sub ((omegaTrans N) _ hn)) hd hs

theorem Shared.words (h : Shared j c) (hd : RealImage N c d) (hu : Words N d u) :
    Words M (j.up d) (j.up u) := by
  intro v
  rw [j.members,Word,←j.omega]
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨n,hn,k⟩ := (hu _).mp hs
    exact ⟨_,j.mem.mpr hn,j.mapUp k⟩
  rintro ⟨m,hm,k⟩
  obtain ⟨n,hn,rfl⟩ := (j.members _ _).mp hm
  obtain ⟨s,hs,rfl⟩ := h.history hd hn k
  exact ⟨_,(hu _).mpr ⟨_,hn,hs⟩,rfl⟩

theorem Shared.positions (h : Shared j c) (ad : AD N) (hd : RealImage N c d)
    {A : M.obj} (p : Positions M (j.up d) (j.up b) A) :
    ∃ a, Positions N d b a ∧ RealImage N c a ∧ j.up a = A := by
  obtain ⟨u,hu⟩ := wordsExist d
  have q := wordsReal h.cantor ad hd hu
  have sub : M.sub A (j.up u) := by
    intro v hv
    obtain ⟨m,hm,_,k⟩ := (p _).mp hv
    exact (h.words hd hu _).mpr ⟨_,hm,k⟩
  obtain ⟨a,rfl⟩ := imageFull j q h.full _ sub
  refine ⟨a,fun s => ?_,q.sub (j.sub.mp sub),rfl⟩
  rw [←j.mem,p,←j.omega]
  constructor
  · rintro ⟨m,hm,t,k⟩
    obtain ⟨n,hn,rfl⟩ := (j.members _ _).mp hm
    exact ⟨_,hn,(h.turn hn).mp t,j.mapDown k⟩
  rintro ⟨n,hn,t,k⟩
  exact ⟨_,j.mem.mpr hn,(h.turn hn).mpr t,j.mapUp k⟩

end IU611.L
