import RelayAttemptIterabilityNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def AttemptCanonicalRead (M : ZFCModel.{0}) (n e f c x y : M.obj) :=
  (∃ k, M.mem k n ∧ M.atPair e k x) ∧
  ∃ u, M.atPair f x u ∧ M.atPair c u y

theorem actual_attempt_canonical_row {n e f c A B Q : M.obj}
    (em : M.Map e M.omega A) (fm : M.Map f A B) (cm : M.Map c B Q)
    (fi : M.InjOn f A) (ci : M.InjOn c B)
    (fe : ∀ x y, M.mem x A → M.mem y A → (M.mem x y ↔ M.mem (M.app f x) (M.app f y)))
    (ce : ∀ x y, M.mem x B → M.mem y B → (M.mem x y ↔ M.mem (M.app c x) (M.app c y)))
    : ∃ a σ, AttemptPrefixDomain M e n a ∧ AttemptAtomic M σ a Q ∧
      ∀ x y, M.atPair σ x y ↔ AttemptCanonicalRead M n e f c x y := by
  obtain ⟨a,aa⟩ := M.cut A (push n (M.env e))
    (fun q => ∃ k, M.mem k (q 1) ∧ M.atPair (q 2) k (q 0)) (by sets16410)
  change ∀ x, M.mem x a ↔ M.mem x A ∧ ∃ k, M.mem k n ∧ M.atPair e k x at aa
  have dom : AttemptPrefixDomain M e n a := fun x =>
    (aa _).trans ⟨And.right,fun h => by
      obtain ⟨k,kn,kx⟩ := h
      exact ⟨(pair_domain em kx).2,k,kn,kx⟩⟩
  obtain ⟨σ,s⟩ := M.relate a Q (push n (push e (push f (M.env c))))
    (fun q => AttemptCanonicalRead M (q 2) (q 3) (q 4) (q 5) (q 0) (q 1))
    (by unfold AttemptCanonicalRead; sets16410)
  change M.Rel a Q σ (AttemptCanonicalRead M n e f c) at s
  have inside {x y : M.obj} (h : AttemptCanonicalRead M n e f c x y) :
      M.mem x a ∧ M.mem y Q ∧ M.app c (M.app f x) = y := by
    obtain ⟨kx,u,fx,uy⟩ := h
    exact ⟨(dom _).mpr kx,(pair_domain cm uy).2,
      (congrArg (M.app c) (map_at fm fx)).trans (map_at cm uy)⟩
  obtain ⟨ss,read⟩ := s.map (by
    intro x xa
    have xA := ((aa _).mp xa).1
    have uB := (fm.2 _ xA).1
    exact ⟨_,(cm.2 _ uB).1,⟨(dom _).mp xa,_,(fm.2 _ xA).2,(cm.2 _ uB).2⟩,
      fun y _ h => (inside h).2.2.symm⟩)
  refine ⟨a,σ,dom,⟨LevyGraph.of_map ss,?_⟩,?_⟩
  · intro x y u v xu yv
    obtain ⟨xa,uq⟩ := pair_domain ss xu
    obtain ⟨ya,vq⟩ := pair_domain ss yv
    have xA := ((aa _).mp xa).1
    have yA := ((aa _).mp ya).1
    have xB := (fm.2 _ xA).1
    have yB := (fm.2 _ yA).1
    rw [← (inside ((s.2 _ _ xa uq).mp xu)).2.2,← (inside ((s.2 _ _ ya vq).mp yv)).2.2]
    exact ⟨⟨fun h => congrArg (M.app c ∘ M.app f) h,
      fun h => fi _ _ xA yA (ci _ _ xB yB h)⟩,(fe _ _ xA yA).trans (ce _ _ xB yB)⟩
  · intro x y
    constructor
    · intro xy
      obtain ⟨xa,yq⟩ := pair_domain ss xy
      exact (s.2 _ _ xa yq).mp xy
    · intro r
      obtain ⟨xa,yq,_⟩ := inside r
      exact (s.2 _ _ xa yq).mpr r

end IU13B2.Dyadic.InternalTree.Loom
