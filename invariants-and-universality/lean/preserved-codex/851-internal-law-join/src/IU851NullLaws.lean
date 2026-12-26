import IU851Indicator
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1900000
set_option maxRecDepth 3500

def ProviderProb (M : Model.{u}) (μ : M.obj) :=
  IU845.Probability M.omega (full M) (C M) μ (IU845.Borel M.omega (C M))

theorem empty_eq {v : M.obj} (e : IU845.EmptySet v) : v = M.empty :=
  M.ext _ _ fun x => iff_of_false (e x) (M.empty_spec x)

theorem zero845 {μ : M.obj} (p : ProviderProb M μ) :
    IU845.At μ M.empty M.empty := by
  have a := at_read p.1.1 ((borel _).mpr (borel_empty M))
  have z := empty_eq (p.1.2.1 _ _ M.empty_spec a)
  rwa [z] at a

theorem conull845 {μ E : M.obj} (p : ProviderProb M μ) (e : Borel M E)
    (z : read M μ E = M.empty) : IU845.At μ (compl M (C M) E) (full M) := by
  have a := at_read p.1.1 ((borel _).mpr e)
  have b := at_read p.1.1 ((borel _).mpr (borel_complement e))
  rw [z] at a
  have h := p.1.2.2.1 E (compl M (C M) E) (C M) M.empty (read M μ (compl M (C M) E)) (full M)
    (fun x h k => ((mem_compl (C M) E x).mp k).2 h)
    (fun x => by
      change M.mem x (C M) ↔ M.mem x E ∨ M.mem x (compl M (C M) E)
      rw [mem_compl]
      constructor
      · intro c
        exact (Classical.em (M.mem x E)).imp_right (fun n => ⟨c,n⟩)
      · exact fun r => r.elim (e.1 x) And.left) a b p.2
  have u : read M μ (compl M (C M) E) = full M := by
    rcases h with ⟨_,v⟩|⟨_,v⟩|⟨n,_⟩
    · exact v
    · exact (full_ne_zero M v.symm).elim
    · exact (n M.empty_spec).elim
  rwa [u] at b

/-- For a binary target, all completed pushforward values are recovered
from just the Borel null covers of small inverse images. -/
theorem values845 {q Y W μ τ : M.obj} (s : Surjection M Y q) (h : Ultra M Y W)
    (p : ProviderProb M μ) (i : IU845.Indicator M.empty (full M) Y W τ) :
    (∀ A, IU845.Sub A Y → ∃ S v, IU845.Pre (C M) q A S ∧
      IU845.Completed M.omega (C M) μ S v ∧ IU845.At τ A v) ↔
    CoversSmall M Y q W μ := by
  constructor
  · intro t A a n
    obtain ⟨S,v,r,⟨_,_,U,_,u,_,d,_,b⟩,k⟩ := t A a
    obtain rfl := (preimage s _ _).mp r
    have e := ((i.2 A a v).mp k).resolve_left (fun g => n g.1)
    exact ⟨U,(borel _).mp u,(typed p.1.1 b).2.2.trans e.2,d⟩
  · intro t A a
    by_cases l : M.mem A W
    · have n : ¬ M.mem (compl M Y A) W := by
        intro k
        obtain ⟨x,u,v⟩ := choices h k l
        exact ((mem_compl _ _ _).mp u).2 v
      obtain ⟨E,e,z,u⟩ := t _ (fun x b => ((mem_compl _ _ _).mp b).1) n
      rw [pre_compl s] at u
      refine ⟨_,_,(preimage s _ _).mpr rfl,
        ⟨pre_sub _ _,_,_,(borel _).mpr (borel_complement e),(borel _).mpr (borel_space M),
          ?_,pre_sub _ _,conull845 p e z,p.2⟩,(i.2 _ a _).mpr (.inl ⟨l,rfl⟩)⟩
      intro x b
      obtain ⟨c,d⟩ := (mem_compl _ _ _).mp b
      exact Classical.byContradiction fun k => d (u x ((mem_compl _ _ _).mpr ⟨c,k⟩))
    obtain ⟨E,e,z,u⟩ := t A a l
    have k := at_read p.1.1 ((borel _).mpr e)
    rw [z] at k
    exact ⟨_,_,(preimage s _ _).mpr rfl,
      ⟨pre_sub _ _,_,_,(borel _).mpr (borel_empty M),(borel _).mpr e,
        empty_sub _,u,zero845 p,k⟩,(i.2 A a _).mpr (.inr ⟨l,rfl⟩)⟩

theorem represented845 {q Y W : M.obj} (ad : AD M) (s : Surjection M Y q) (h : Ultra M Y W) :
    IU845.Represented M.omega (C M) (full M) Y q (recode M (kappa M Y W)) ↔
      ∃ μ, ProviderProb M μ ∧ CoversSmall M Y q W μ := by
  constructor
  · rintro ⟨μ,⟨p,_,v⟩,t⟩
    exact ⟨μ,⟨p,t⟩,(values845 s h ⟨p,t⟩ (lift_indicator Y W)).mp v⟩
  · rintro ⟨μ,p,v⟩
    have o := (typed p.1.1 p.2).2.1
    exact ⟨μ,⟨p.1,(probability845 ad h o).1,
      (values845 s h p (lift_indicator Y W)).mpr v⟩,p.2⟩

theorem represented851 {q Y W : M.obj} (s : Surjection M Y q) (h : Ultra M Y W) :
    LawRepresentation M Y q (kappa M Y W) ↔
      ∃ μ, BorelProb M μ ∧ CoversSmall M Y q W μ :=
  (laws_represent_iff _ _ _).symm.trans (representation_iff_covers s h)

end IU851.Join
