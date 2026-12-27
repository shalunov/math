import Standard824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {X p y : M.obj}
include h
theorem bounded_subset (f : Formula) (v : Nat → M.obj)
    (m : ∀ i, i + 1 < width f → M.mem (v i) X)
    (e : ∀ u, M.mem u y ↔ M.mem u X ∧ interp M (fun x => M.mem x X) (push u v) f) :
    produced M p X y := by
  obtain ⟨s,g,q⟩ := env_prefix h X v (width f - 1) (fun i b => m i (by omega))
  refine ⟨term M f,s,term_ok h f,g,?_⟩
  intro u
  rw [e]
  refine and_congr_right fun a => ?_
  have r : ∀ t, cons M X s u t → (trueAt M X p (term M f) t ↔
      interp M (fun x => M.mem x X) (push u v) f) := by
    intro t b
    exact standard h p f b.1 (fun i d => fits_push h q b i (by omega))
  constructor
  · exact fun z t b => (r _ b).mpr z
  · intro z
    obtain ⟨t,b⟩ := push_env h g a
    exact (r t b).mp (z t b)

theorem whole (p X : M.obj) : produced M p X X := by
  refine bounded_subset h (.eq 0 0) (fun _ => X) ?_ ?_
  · intro i e
    simp [width] at e
  · intro u
    simp [interp]

theorem old (p : M.obj) (tr : M.isTrans X) (m : M.mem y X) : produced M p X y := by
  refine bounded_subset h (.mem 0 1) (fun _ => y) (fun _ _ => m) ?_
  intro u
  exact ⟨fun e => ⟨tr _ m _ e,e⟩,And.right⟩

theorem relative (e : M.sub p X) : produced M p X p := by
  let c := node M (number M 2) M.empty M.empty
  have r : expression M c := atomic h (.inr (.inr rfl)) h.zero_nat h.zero_nat
  refine ⟨c,M.empty,r,nil_env h X,?_⟩
  intro u
  have j : ∀ t, cons M X M.empty u t → (trueAt M X p c t ↔ M.mem u p) := by
    intro t b
    have z := true_atom (p := p) h b.1 (.inr (.inr rfl)) h.zero_nat h.zero_nat b.2.1 b.2.1
    simpa [c,tag_eq h] using z
  constructor
  · exact fun m => ⟨e _ m,fun t b => (j t b).mpr m⟩
  · rintro ⟨m,v⟩
    obtain ⟨t,b⟩ := push_env h (nil_env h X) m
    exact (j _ b).mp (v t b)

theorem pair_subset (p : M.obj) {x : M.obj} (u : M.mem x X) (v : M.mem y X) :
    produced M p X (M.pair x y) := by
  let f := either (.eq 0 1) (.eq 0 2)
  refine bounded_subset h f (push x fun _ => y) ?_ ?_
  · intro i _
    cases i
    · exact u
    · exact v
  · intro t
    rw [h.pair_spec]
    simp only [f,either,neg,interp,push]
    grind

omit h in
theorem ordinal_test (t : M.isTrans X) (m : M.mem y X) (v : Nat → M.obj) :
    interp M (fun x => M.mem x X) (push y v) (Rank.F.ordinal 0) ↔ M.Ordinal y := by
  have tr : ∀ a s i, M.mem a X → s i = a →
      (interp M (fun x => M.mem x X) s (Rank.F.tr i) ↔ M.isTrans a) := by
    intro a s i ma g
    simp only [Rank.F.tr,interp,push,g,Sets.isTrans,Sets.sub]
    exact ⟨fun q x b z c => q x (t _ ma _ b) b z (t _ (t _ ma _ b) _ c) c,
      fun q x _ b z _ c => q _ b _ c⟩
  have both' : ∀ s a b, interp M (fun x => M.mem x X) s (both a b) ↔
      interp M (fun x => M.mem x X) s a ∧ interp M (fun x => M.mem x X) s b := by
    intro s a b
    simp only [both,neg,interp]
    grind
  rw [Rank.F.ordinal,both',tr _ _ _ m rfl,both']
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · simp only [interp,push]
    exact ⟨fun q x b => (tr _ _ _ (t _ m _ b) rfl).mp (q x (t _ m _ b) b),
      fun q x _ b => (tr _ _ _ (t _ m _ b) rfl).mpr (q _ b)⟩
  · simp only [interp,push,either,neg]
    constructor
    · intro q x z a b
      have := q x (t _ m _ a) z (t _ m _ b) a b
      grind
    · intro q x _ z _ a b
      have := q x z a b
      grind
end Brief824.Relative
