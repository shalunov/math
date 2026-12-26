import IU851Tags
import IU851NullCovers
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1900000
set_option maxRecDepth 3500

theorem table_iff {f : M.obj} {D : M.obj → Prop} {v : M.obj → M.obj}
    (g : ∀ t, M.mem t f ↔ ∃ x, D x ∧ t = M.ordered x (v x)) (x y : M.obj) :
    M.atPair f x y ↔ D x ∧ y = v x := by
  constructor
  · intro h
    obtain ⟨a,d,e⟩ := (g _).mp h
    obtain ⟨rfl,r⟩ := op_inj (M:=M) e
    exact ⟨d,r⟩
  · rintro ⟨d,rfl⟩
    exact (g _).mpr ⟨x,d,rfl⟩

theorem recoded_entries {f : M.obj} {D : M.obj → Prop} {v : M.obj → M.obj}
    (g : ∀ t, M.mem t f ↔ ∃ x, D x ∧ t = M.ordered x (v x)) (t : M.obj) :
    M.mem t (recode M f) ↔ ∃ x, D x ∧ t = M.ordered x (swap M (v x)) := by
  rw [recode_spec]
  constructor
  · rintro ⟨x,y,p,t⟩
    obtain ⟨d,rfl⟩ := (table_iff g _ _).mp p
    exact ⟨x,d,t⟩
  · rintro ⟨x,d,rfl⟩
    exact ⟨_,_,(table_iff g _ _).mpr ⟨d,rfl⟩,rfl⟩

theorem lift_indicator (Y W : M.obj) :
    IU845.Indicator M.empty (full M) Y W (recode M (kappa M Y W)) := by
  have p := recoded_entries (indicator_spec Y W)
  have e (A v : M.obj) : IU845.At (recode M (kappa M Y W)) A v ↔
      M.sub A Y ∧ v = swap M (ind M W A) := (edge845 _ _ _).trans (table_iff p _ _)
  constructor
  · constructor
    · intro t h
      obtain ⟨A,a,rfl⟩ := (p _).mp h
      refine ⟨_,_,a,?_,(op845 _ _ _).mpr rfl⟩
      unfold ind
      split
      · exact .inr (swap_one _)
      · exact .inl (swap_zero _)
    intro A a
    exact ⟨_,(e _ _).mpr ⟨a,rfl⟩,fun _ h => ((e _ _).mp h).2⟩
  intro A a v
  rw [e,and_iff_right (show M.sub A Y from a),mem845]
  by_cases h : M.mem A W <;> simp [ind,h,swap_zero,swap_one]

theorem indicator_unique {Y W τ : M.obj}
    (p : IU845.Indicator M.empty (full M) Y W τ) : τ = recode M (kappa M Y W) := by
  have b := lift_indicator Y W
  apply M.ext
  intro t
  constructor
  · intro i
    obtain ⟨A,v,a,_,e⟩ := p.1.1 t i
    obtain rfl := (op845 _ _ _).mp e
    exact (edge845 _ _ _).mp ((b.2 A a v).mpr ((p.2 A a v).mp ((edge845 _ _ _).mpr i)))
  · intro i
    obtain ⟨A,v,a,_,e⟩ := b.1.1 t i
    obtain rfl := (op845 _ _ _).mp e
    exact (edge845 _ _ _).mp ((p.2 A a v).mpr ((b.2 A a v).mp ((edge845 _ _ _).mpr i)))

theorem commute_codes (Y W coin : M.obj) :
    IU845.Commutes M.omega (C M) (recode M coin) M.empty Y W ↔
    IU845.Commutes M.omega (C M) coin M.empty Y W := by
  have z (B : M.obj) := (recode_zero coin B).trans (edge845 coin B M.empty).symm
  simp only [IU845.Commutes,IU845.Null,z]

theorem compare_commutation {Y W : M.obj} (h : Ultra M Y W) :
    LawCommutation M Y (kappa M Y W) ↔
    ∃ coin, Fair M coin ∧ IU845.Commutes M.omega (C M) (recode M coin) M.empty Y W := by
  rw [←laws_commute_iff h]
  exact exists_congr fun coin => and_congr_right fun g =>
    ((commute_codes Y W coin).trans (sections Y W coin g.1)).symm

theorem exact_preimages {μ q Y W : M.obj} (s : Surjection M Y q)
    (h : Ultra M Y W) (p : BorelProb M μ) :
    PushGraph M Y q μ (kappa M Y W) ↔
    ∀ A, IU845.Sub A Y → ∃ S v, IU845.Pre (C M) q A S ∧
      IU845.Completed M.omega (C M) (recode M μ) S v ∧
      IU845.At (recode M (kappa M Y W)) A v := by
  rw [push_iff_completed Y q W p]
  constructor
  · intro t A a
    obtain ⟨L,U,l,u,b,c,_,x,y⟩ := (completion_iff_sandwich p).mp (t A a)
    exact ⟨_,swap M (ind M W A),(preimage s _ _).mpr rfl,
      ⟨pre_sub _ _,L,U,(borel _).mpr l,(borel _).mpr u,b,c,
        (recode_at _ _ _).mpr ((table_iff p.graph _ _).mpr ⟨l,x.symm⟩),
        (recode_at _ _ _).mpr ((table_iff p.graph _ _).mpr ⟨u,y.symm⟩)⟩,
      (recode_at _ _ _).mpr ((indicator_spec Y W _).mpr ⟨A,a,rfl⟩)⟩
  · intro t
    apply (covers_iff_completed s h p).mp
    intro A a n
    obtain ⟨S,v,r,⟨_,_,U,_,u,_,d,_,b⟩,k⟩ := t A a
    obtain rfl := (preimage s _ _).mp r
    have z := (((lift_indicator Y W).2 A a v).mp k).resolve_left (fun e => n e.1)
    rw [z.2,recode_zero] at b
    exact ⟨U,(borel _).mp u,((table_iff p.graph _ _).mp b).2.symm,d⟩

theorem compare_representation {Y W q : M.obj} (s : Surjection M Y q)
    (h : Ultra M Y W) :
    LawRepresentation M Y q (kappa M Y W) ↔
    ∃ μ, BorelProb M μ ∧ ∀ A, IU845.Sub A Y → ∃ S v, IU845.Pre (C M) q A S ∧
      IU845.Completed M.omega (C M) (recode M μ) S v ∧
      IU845.At (recode M (kappa M Y W)) A v :=
  exists_congr fun _ => and_congr_right fun p => exact_preimages s h p

end IU851.Join
