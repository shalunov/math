import IU851Interface
import IU851Countable
open IU16410 IU823FO
noncomputable section
namespace IU851
universe u
variable {M : Model.{u}}
open Classical

/-- A form of the representation side that never evaluates μ outside
its Borel domain and uses no assignment of hulls. -/
def CoversSmall (M : Model.{u}) (Y q W μ : M.obj) :=
  ∀ A, M.sub A Y → ¬ M.mem A W →
    ∃ E, Borel M E ∧ read M μ E = M.empty ∧ M.sub (pre M q A) E

theorem covers_iff_completed {Y q W μ : M.obj}
    (hq : Surjection M Y q) (h : Ultra M Y W) (m : BorelProb M μ) :
    CoversSmall M Y q W μ ↔
      ∀ A, M.sub A Y → CompletedAt M μ (pre M q A) (ind M W A) := by
  constructor
  · intro cov A a
    refine ⟨pre_sub _ _,?_⟩
    by_cases b : M.mem A W
    · have disj : ¬ M.mem (compl M Y A) W := by
        intro l
        obtain ⟨y,c,d⟩ := choices h b l
        exact ((mem_compl _ _ _).mp d).2 c
      obtain ⟨E,e,n,u⟩ := cov _ (fun y c => ((mem_compl _ _ _).mp c).1) disj
      rw [pre_compl hq] at u
      refine ⟨C M,borel_space M,⟨E,e,n,?_⟩,m.one.trans ((mem_ind _ _).mpr b).symm⟩
      intro x hx ne
      exact ⟨fun _ => hx,fun _ => Classical.byContradiction fun k =>
        ne (u x ((mem_compl _ _ _).mpr ⟨hx,k⟩))⟩
    · obtain ⟨E,e,n,u⟩ := cov A a b
      refine ⟨M.empty,borel_empty M,⟨E,e,n,?_⟩,by simp [ind,b,m.zero]⟩
      intro x _ ne
      exact iff_of_false (fun k => ne (u x k)) (M.empty_spec x)
  · intro rep A a b
    obtain ⟨_,U,_,u,_,sub,_,_,z⟩ := (completion_iff_sandwich m).mp (rep A a)
    exact ⟨U,u,by simpa [ind,b] using z,sub⟩

theorem representation_iff_covers {Y q W : M.obj}
    (hq : Surjection M Y q) (h : Ultra M Y W) :
    Represents M Y q W ↔ ∃ μ, BorelProb M μ ∧ CoversSmall M Y q W μ :=
  exists_congr fun _ => and_congr_right fun m => (covers_iff_completed hq h m).symm

/-- Restrict commutation to saturated tests on representatives without
losing a single internal relation on the quotient. -/
def RepresentativeTests (M : Model.{u}) (Y q W : M.obj) :=
  ∃ coin, Fair M coin ∧ ∀ G, Rel M (C M) G → Saturated M q G →
    ∃ B, M.mem B W ∧ ∀ x, M.mem x (C M) → M.mem (read M q x) B →
      AEEqual M coin (hit M Y W (descendTest M Y q G)) (col M G x)

theorem commutation_iff_tests {Y q : M.obj} (hq : Surjection M Y q) (W : M.obj)
    (h : Ultra M Y W) : Commutes M Y W ↔ RepresentativeTests M Y q W := by
  constructor
  · rintro ⟨coin,c,t⟩
    refine ⟨coin,c,fun G g sat => ?_⟩
    obtain ⟨B,b,e⟩ := t _ (descend_exact Y q G).rel
    refine ⟨B,b,fun x hx i => ?_⟩
    have a : AEEqual M coin (hit M Y W (descendTest M Y q G))
        (col M (descendTest M Y q G) (read M q x)) := e (read M q x) i
    rwa [← lift_col hx q (descendTest M Y q G),lift_descend hq g sat] at a
  · rintro ⟨coin,c,t⟩
    refine ⟨coin,c,fun H rel => ?_⟩
    obtain ⟨B,b,e⟩ := t _ (lift_exact q H).rel (lift_saturated q H)
    refine ⟨B,b,fun y hy => ?_⟩
    obtain ⟨x,hx,rfl⟩ := hq.2 y ((M.power_spec Y B).mp (h.typed _ b) y hy)
    have a := e x hx hy
    rwa [lift_col hx,descend_lift hq rel] at a

/-- Exact change of language, isolating the remaining mathematical task
on the raw carrier. The equivalence between the two right-hand sides
is not asserted. -/
theorem representation_851_raw_reduction (M : Model.{u}) :
    Representation851 M ↔
      (AD M → ∀ Y q W, Surjection M Y q → CountableFibres M Y q → Ultra M Y W →
        (RepresentativeTests M Y q W ↔ ∃ μ, BorelProb M μ ∧ CoversSmall M Y q W μ)) := by
  constructor
  · intro rep ad Y q W s c h
    exact (commutation_iff_tests s W h).symm.trans
      ((rep ad Y q W s c h).trans (representation_iff_covers s h))
  · intro raw ad Y q W s c h
    exact (commutation_iff_tests s W h).trans
      ((raw ad Y q W s c h).trans (representation_iff_covers s h).symm)

#print axioms representation_851_raw_reduction
end IU851
