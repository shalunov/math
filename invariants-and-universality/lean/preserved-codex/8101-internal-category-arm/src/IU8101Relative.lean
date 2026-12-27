import IU8101RestrictIdeal

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace Category
variable {X Dm C R E W O U L x y z t : M.obj} {h n m : N M}
open ProductSpace

variable {D Y I J : M.obj} {P : M.obj → Prop}

def RelativeSmall (M : Model.{u}) (U Dm D I : M.obj) (P : M.obj → Prop) :=
  let A := space M U Dm D I
  ∃ G, On M M.omega G ∧
    (∀ j : N M, A.Thin (fun z => M.mem z (read M G j.v))) ∧
    ∀ z, M.mem z A.Y → P z → ∃ j : N M, M.mem z (read M G j.v)

theorem projection_open (p : Codes M X Dm C R) (k : M.sub I M.omega) (U : M.obj)
    (u : M.sub (Part M U M.omega) (Part M X M.omega))
    (o : (full M U Dm C).Open P) :
    (space M U Dm C I).Open (fun z => ∃ x, M.mem x (Part M U M.omega) ∧
      P x ∧ rest M I x = z) := by
  obtain ⟨J,s⟩ := splitting p k
  let B := full M X Dm C
  rintro _ _ ⟨x,hx,v,rfl⟩
  obtain ⟨n,w⟩ := o _ hx v
  have t := rest_mem s.other hx
  refine ⟨n,fun y hy l => ?_⟩
  let z := B.merge I y (rest M J x)
  have hz : M.mem z (Part M U M.omega) := by
    refine (mem_part _ _ _ _).mpr ⟨(rest_spec _ _ _).1,fun i hi => ?_⟩
    unfold z
    rw [s.merge_spec _ _ _ hi]
    by_cases a : M.mem i I
    · rw [ite_eq_left a]
      exact ((mem_part _ _ _ _).mp hy).2 i a
    rw [ite_eq_right a]
    exact ((mem_part _ _ _ _).mp t).2 _ ((s.right _).mpr ⟨hi,a⟩)
  have b : rest M I z = y := by
    apply On.ext (rest_spec _ _ _).1 ((mem_part _ _ _ _).mp hy).1
    intro i hi
    unfold z
    rw [(rest_spec _ _ _).2 _ hi,s.merge_spec _ _ _ (k i hi),ite_eq_left hi]
  have a : (B.block I).Near n (rest M I x) y := l
  have h := s.near a (s.second.diag (rest_mem s.other (u _ hx)) n)
  erw [s.assemble (u _ hx)] at h
  exact ⟨z,hz,w _ hz h,b⟩

namespace Restriction
variable (r : Restriction M X Dm C R U Y D)
include r
theorem subpart (k : M.sub I M.omega) : M.sub (Part M U I) (Part M Y I) := by
  intro z hz
  obtain ⟨a,h⟩ := (mem_part _ _ _ _).mp hz
  exact (mem_part _ _ _ _).mpr ⟨a,fun i t => r.lower ⟨i,k _ t⟩ _ (h _ t)⟩

omit r in
theorem members (k : M.sub I M.omega) (hx : M.mem x (Part M Y I)) :
    M.mem x (Part M U I) ↔ Within M I U x :=
  ⟨fun a _ h => ((mem_part _ _ _ _).mp a).2 _ h,fun a =>
    (mem_part _ _ _ _).mpr ⟨((mem_part _ _ _ _).mp hx).1,fun i h => a ⟨i,k i h⟩ h⟩⟩

theorem relative (ad : AD M) (k : M.sub I M.omega) :
    RelativeSmall M U Dm D I P ↔ (space M Y Dm D I).Small P := by
  let T := space M Y Dm D I
  let B := space M U Dm D I
  have q : T.Valid := ⟨k,R,r.codes⟩
  have u (a) : M.mem (T.center a) B.Y :=
    (members k (q.point a)).mpr (r.centers I a)
  constructor
  · rintro ⟨G,_,h,g⟩
    let F := fun (j : N M) z => Within M I U z ∧ M.mem z (read M G j.v)
    have d : IU8111DC.FamilyD F := fun j v => (withinD _ _ v).and (v.mem ((V.const G).rd j.v))
    have t (j) : T.Thin (F j) := by
      intro a
      obtain ⟨b,l,w⟩ := h j a
      have o := (q.ball_open a).inter (q.ball_open b) q
      obtain ⟨c,_,f⟩ := o.basis q (q.point b) ⟨l _ (u b) (q.basic b),q.basic b⟩
      exact ⟨c,fun x hx e => (f _ hx e).1,fun x hx e v =>
        w x ((members k hx).mpr v.1) (f _ hx e).2 v.2⟩
    have v := small_countable ad d (fun j => (t j).small (fun l => d (Num.const _) l))
    apply ((r.dense_subproduct ad k).union v).mono
    intro x hx a
    by_cases l : Within M I U x
    · obtain ⟨i,e⟩ := g x ((members k hx).mpr l) a
      exact .inr ⟨i,l,e⟩
    exact .inl l
  intro v
  obtain ⟨G,a,b,w⟩ := (small_cover q).mp v
  refine ⟨G,a,fun j c => ?_,fun x hx => w _ (r.subpart k _ hx)⟩
  obtain ⟨e,l,t⟩ := (b j).2.2 c
  exact ⟨e,fun x hx => l x (r.subpart k _ hx),fun x hx => t x (r.subpart k _ hx)⟩

theorem relative_baire (ad : AD M) (k : M.sub I M.omega) (a : N M) :
    ¬ RelativeSmall M U Dm D I ((space M U Dm D I).Ball a) := by
  have v : (space M Y Dm D I).Valid := ⟨k,R,r.codes⟩
  exact fun h => v.baire a ((r.relative ad k).mp h)

theorem relative_cylinder (ad : AD M) (k : M.sub I (initial M n.v))
    (t : (space M X Dm C I).Small P) :
    RelativeSmall M U Dm D M.omega (fun z => P (rest M I z)) :=
  (r.relative ad (fun _ h => h)).mpr (r.small_cylinder ad k t)
end Restriction
end Category
end IU8101.FO
