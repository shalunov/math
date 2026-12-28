import RelaySeedIntrinsicQuotientNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

structure SeedUltra (V : ZFCModel.{0}) (D F : V.obj)  : Prop extends SeedFilter V D F where
  complement : ∀ A C, V.sub A D →
    (∀ x, V.mem x C ↔ V.mem x D ∧ ¬ V.mem x A) → (V.mem C F ↔ ¬ V.mem A F)

private theorem extTestSet {D A f g : V.obj} (ff : V.Map f D A) (gg : V.Map g D A)
    (b : Bool) : ∃ C, ∀ x, V.mem x C ↔ V.mem x D ∧ testAt V b (V.app f x) (V.app g x) := by
  have form : V.D (fun s =>
      ∃ u v, V.atPair (s 1) (s 0) u ∧ V.atPair (s 2) (s 0) v ∧ testAt V b u v) := by
    cases b <;> unfold testAt <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> sets16410
  obtain ⟨C,c⟩ := V.cut D (push f (V.env g))
    (fun s => ∃ u v, V.atPair (s 1) (s 0) u ∧ V.atPair (s 2) (s 0) v ∧ testAt V b u v) form
  change ∀ x, V.mem x C ↔ V.mem x D ∧
    ∃ u v, V.atPair f x u ∧ V.atPair g x v ∧ testAt V b u v at c
  exact ⟨C,fun x => (c x).trans (and_congr_right fun xD =>
    ⟨fun ⟨_,_,a,t,j⟩ => (map_at ff a).symm ▸ ((map_at gg t).symm ▸ j),
      fun j => ⟨_,_,(ff.2 _ xD).2,(gg.2 _ xD).2,j⟩⟩)⟩

private theorem sepWitness {A a b : V.obj} (tr : V.isTrans A) (aa : V.mem a A) (ba : V.mem b A)
    (ne : a ≠ b) : ∃ x, V.mem x A ∧
      ((V.mem x a ∧ ¬ V.mem x b) ∨ (V.mem x b ∧ ¬ V.mem x a)) := by
  by_contra! all
  apply ne
  apply V.laws.ext
  intro x
  exact ⟨fun xa => (all _ (tr _ aa _ xa)).1 xa,
    fun xb => (all _ (tr _ ba _ xb)).2 xb⟩

private theorem filterDisjoint {D F I J : V.obj} (uf : SeedFilter V D F)
    (i : V.mem I F) (j : V.mem J F) (no : ∀ x, V.mem x I → ¬ V.mem x J) : False :=
  uf.proper (uf.meet _ _ _ i j (fun x =>
    iff_of_false (V.laws.empty_spec _) (fun q => no x q.1 q.2)))

/-- Extensionality in the intrinsic bounded quotient uses the actual
complete internal stock and a model-coded choice of a separating
member. The orientation is selected by the original ultrafilter,
not by an externally selected favorable set. -/
theorem intrinsic_bounded_seed_extensional {D F H A U q μ : V.obj}
    (uf : SeedUltra V D F) (stock : ∀ f, V.mem f H ↔ V.Map f D A)
    (tr : V.isTrans A) (nonempty : ∃ a, V.mem a A)
    (qm : V.Map q H U) (onto : V.Onto q H U)
    (eq : ∀ f g, V.mem f H → V.mem g H → (V.app q f = V.app q g ↔ modSeed V D F f g true))
    (rel : ∀ f g, V.mem f H → V.mem g H →
      (V.atPair μ (V.app q f) (V.app q g) ↔ modSeed V D F f g false)) :
    ∀ u v, V.mem u U → V.mem v U → u ≠ v →
      ∃ w, V.mem w U ∧
        ((V.atPair μ w u ∧ ¬ V.atPair μ w v) ∨ (V.atPair μ w v ∧ ¬ V.atPair μ w u)) := by
  intro u v uu vu ne
  obtain ⟨f,fh,rfl⟩ := onto _ uu
  obtain ⟨g,gh,rfl⟩ := onto _ vu
  have ff := (stock _).mp fh
  have gg := (stock _).mp gh
  obtain ⟨B,br⟩ := extTestSet ff gg true
  have neq : ¬ V.mem B F := fun b => ne ((eq _ _ fh gh).mpr ⟨B,b,br⟩)
  obtain ⟨C,cr⟩ := V.cut D (V.env B) (fun s => ¬ V.mem (s 0) (s 1)) (by sets16410)
  change ∀ i, V.mem i C ↔ V.mem i D ∧ ¬ V.mem i B at cr
  have cf := (uf.complement _ _ (fun x h => ((br _).mp h).1) cr).mpr neq
  obtain ⟨R,rr⟩ := V.relate D A (push C (push f (V.env g)))
    (fun s => V.mem (s 0) (s 2) → ∃ a b, V.atPair (s 3) (s 0) a ∧ V.atPair (s 4) (s 0) b ∧
      ((V.mem (s 1) a ∧ ¬ V.mem (s 1) b) ∨ (V.mem (s 1) b ∧ ¬ V.mem (s 1) a))) (by sets16410)
  change V.Rel D A R (fun i x => V.mem i C →
    ∃ a b, V.atPair f i a ∧ V.atPair g i b ∧
      ((V.mem x a ∧ ¬ V.mem x b) ∨ (V.mem x b ∧ ¬ V.mem x a))) at rr
  obtain ⟨a,aa⟩ := nonempty
  obtain ⟨k,km,kr⟩ := select rr (by
    intro i id
    by_cases c : V.mem i C
    · have n := ((cr _).mp c).2
      have fg : V.app f i ≠ V.app g i := fun e => n ((br _).mpr ⟨id,e⟩)
      obtain ⟨x,xA,y⟩ := sepWitness tr (ff.2 _ id).1 (gg.2 _ id).1 fg
      exact ⟨x,xA,fun _ => ⟨_,_,(ff.2 _ id).2,(gg.2 _ id).2,y⟩⟩
    · exact ⟨a,aa,fun no => (c no).elim⟩)
  have kh := (stock _).mpr km
  have sep i (ic : V.mem i C) :
      (V.mem (V.app k i) (V.app f i) ∧ ¬ V.mem (V.app k i) (V.app g i)) ∨
      (V.mem (V.app k i) (V.app g i) ∧ ¬ V.mem (V.app k i) (V.app f i)) := by
    obtain ⟨a,b,x,y,s⟩ := kr _ ((cr _).mp ic).1 ic
    rwa [← map_at ff x,← map_at gg y] at s
  obtain ⟨P,pr⟩ := extTestSet km ff false
  obtain ⟨Q,qr⟩ := extTestSet km gg false
  have characterize {t S : V.obj} (r : ∀ i, V.mem i S ↔
      V.mem i D ∧ testAt V false (V.app k i) (V.app t i)) :
      modSeed V D F k t false ↔ V.mem S F := by
    refine ⟨?_,fun s => ⟨S,s,r⟩⟩
    rintro ⟨T,t,tt⟩
    have e := V.laws.ext T S (fun i => (tt _).trans (r _).symm)
    exact e ▸ t
  have iffP := (rel _ _ kh fh).trans (characterize pr)
  have iffQ := (rel _ _ kh gh).trans (characterize qr)
  refine ⟨V.app q k,(qm.2 _ kh).1,?_⟩
  rw [iffP,iffQ]
  by_cases pf : V.mem P F
  · have cq : ¬ V.mem Q F := by
      intro qf
      obtain ⟨R,r⟩ := V.cut P (V.env C) (fun s => V.mem (s 0) (s 1)) (by sets16410)
      change ∀ x, V.mem x R ↔ V.mem x P ∧ V.mem x C at r
      exact filterDisjoint uf.toSeedFilter (uf.meet _ _ _ pf cf r) qf (by
        intro i iR iQ
        obtain ⟨ip,ic⟩ := (r _).mp iR
        exact (sep _ ic).elim (fun t => t.2 ((qr _).mp iQ).2)
          (fun t => t.2 ((pr _).mp ip).2))
    exact .inl ⟨pf,cq⟩
  · obtain ⟨T,t⟩ := V.cut D (V.env P) (fun s => ¬ V.mem (s 0) (s 1)) (by sets16410)
    change ∀ x, V.mem x T ↔ V.mem x D ∧ ¬ V.mem x P at t
    have tf := (uf.complement _ _ (fun x h => ((pr _).mp h).1) t).mpr pf
    obtain ⟨R,r⟩ := V.cut C (V.env T) (fun s => V.mem (s 0) (s 1)) (by sets16410)
    change ∀ x, V.mem x R ↔ V.mem x C ∧ V.mem x T at r
    have RQ : V.sub R Q := by
      intro x xr
      obtain ⟨xc,xt⟩ := (r _).mp xr
      obtain ⟨xd,xp⟩ := (t _).mp xt
      exact (qr _).mpr ⟨xd,(sep _ xc).elim (fun s => (xp ((pr _).mpr ⟨xd,s.1⟩)).elim) And.left⟩
    exact .inr ⟨uf.up _ _ (uf.meet _ _ _ cf tf r) RQ (fun x h => ((qr _).mp h).1),pf⟩

end IU13B2.Dyadic.InternalTree.Loom
