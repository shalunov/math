import IU8101Covers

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

theorem projection {B : ProductSpace M} {I J : M.obj} {P : M.obj → Prop}
    (s : B.Divides I J) (ad : AD M) (u : (B.block I).Small P) :
    B.Small (fun z => P (rest M I z)) := by
  obtain ⟨G,_,g,h⟩ := (small_cover s.first).mp u
  let F := fun (i : N M) z => M.mem (rest M I z) (read M G i.v)
  have d : IU8111DC.FamilyD F := fun j v => (restV (V.const _) v).mem ((V.const _).rd j.v)
  have t (i) : B.Thin (F i) := by
    intro c
    obtain ⟨a,b,_,_,r⟩ := s.rectangle (s.valid.ball_open c) (s.valid.point c) (s.valid.basic c)
    obtain ⟨l,f,v⟩ := (g i).2.2 a
    obtain ⟨j,w⟩ := s.subrectangle l b
    refine ⟨j,fun z hz e => ?_,fun z hz e => v _ (rest_mem s.sub hz) (w _ hz e).1⟩
    have k := w z hz e
    have m := r (rest M I z) (rest M J z) (rest_mem s.sub hz) (rest_mem s.other hz)
      (f _ (rest_mem s.sub hz) k.1) k.2
    rwa [s.assemble hz] at m
  exact (small_countable ad d (fun i => (t i).small (fun v => d (Num.const _) v))).mono
    (fun z hz e => h _ (rest_mem s.sub hz) e)

theorem failed_cylinder (ad : AD M) (p : CBER M X Dm C R E) (g : GDelta M X Dm W O)
    (l : BoxTable M X Dm O L) (e : TailErgodic M X Dm E h) (n m : N M) :
    let U := Failed M X Dm C E W L h n m
    Cylinder M X Dm C E m U ∧
    ∀ x, M.mem x (Part M X (initial M h.v)) → Meager M X Dm C (tail h) (fun y =>
      M.mem (rest M (initial M m.v) (q M X E M.omega (patch M (initial M h.v) y x))) U) := by
  let F := Failed M X Dm C E W L h n m
  have a : M.sub F (Q M X E (initial M m.v)) := fun _ r => ((failed_spec _ _ _ _ _ _ _ _ _ _ _).mp r).1
  by_cases v : h ≤ n ∧ n < m
  · obtain ⟨U,j,t,b,r,k⟩ := failure ad p g l e v.1 v.2
    have eq : F = U := by
      apply M.ext
      intro z
      exact ⟨fun w => (t z (a z w)).mpr ((failed_spec _ _ _ _ _ _ _ _ _ _ _).mp w).2.2.2,
        fun w => (failed_spec _ _ _ _ _ _ _ _ _ _ _).mpr ⟨j _ w,v.1,v.2,(t _ (j _ w)).mp w⟩⟩
    change Cylinder M X Dm C E m F ∧ _
    subst U
    have i : M.sub (initial M m.v) (initial M m.v) := fun _ w => w
    refine ⟨⟨⟨a,(bounded_chart p.codes i _).mpr b⟩,r⟩,fun x hx => ?_⟩
    have u := ll v.1 (le_of_lt v.2)
    have s := split_remainder p.codes u
    have w := full_split p.codes (split_tail m)
    have d := split_window p.codes u
    apply (projection s ad (k x hx)).mono
    intro y hy z
    have m₁ := regroup p.codes u hx (rest_mem s.sub hy) (rest_mem s.other hy)
    rw [s.assemble hy,full_merge] at m₁
    rw [← q_rest (prefix_sub m),m₁,(w.recover (y:=rest M (tail m) y) (d.pair (y:=rest M (window h m) y) hx (rest_mem s.sub hy)) (rest_mem s.other hy)).1] at z
    exact z
  have z (x) : ¬ M.mem x F := fun u =>
    let w := (failed_spec _ _ _ _ _ _ _ _ _ _ _).mp u
    v ⟨w.2.1,w.2.2.1⟩
  refine ⟨⟨⟨a,?_⟩,small_empty _ (fun _ _ => z _)⟩,fun _ _ => small_empty _ (fun _ _ => z _)⟩
  intro S σ
  obtain ⟨U,t,w⟩ := (test_const _ False).borel S σ
  exact ⟨U,t,fun x => (w x).trans (iff_of_false id (z _))⟩

theorem failed_cover (ad : AD M) (p : CBER M X Dm C R E) (g : GDelta M X Dm W O)
    (l : BoxTable M X Dm O L) (e : TailErgodic M X Dm E h) :
    Covered M X Dm C E (fun t => ¬ Passes M X Dm C E W L h t) := by
  apply cover_of (f:=hi) (G:=fun i => Failed M X Dm C E W L h (lo i) (hi i))
    (Num.norm (V.root M)).hi (failedV _ _ _ _ _ _ _ (Num.norm (V.root M)).lo (Num.norm (V.root M)).hi)
    (fun i => (failed_cylinder ad p g l e _ _).1)
  intro t ht k
  apply byContradiction
  intro w
  apply k
  intro n m a b
  apply byContradiction
  intro r
  apply w
  refine ⟨cp n m,?_⟩
  rw [hi_cp,lo_cp]
  exact (failed_spec _ _ _ _ _ _ _ _ _ _ _).mpr ⟨rest_Q (prefix_sub m) ht,a,b,r⟩

theorem failed_tail (ad : AD M) (p : CBER M X Dm C R E) (g : GDelta M X Dm W O)
    (l : BoxTable M X Dm O L) (e : TailErgodic M X Dm E h)
    (hx : M.mem x (Part M X (initial M h.v))) :
    Meager M X Dm C (tail h) (fun y => ¬ Passes M X Dm C E W L h
      (q M X E M.omega (patch M (initial M h.v) y x))) := by
  let F := fun (i : N M) y =>
    M.mem (rest M (initial M (hi i).v) (q M X E M.omega (patch M (initial M h.v) y x)))
      (Failed M X Dm C E W L h (lo i) (hi i))
  have d : IU8111DC.FamilyD F := fun j v =>
    (restV (prefixV j.hi.v) (qV (V.const _) (V.const _) (V.const _)
      (patchV _ (V.const _) v))).mem (failedV _ _ _ _ _ _ _ j.lo j.hi)
  apply (small_countable ad d (fun i => (failed_cylinder ad p g l e _ _).2 _ hx)).mono
  intro y hy k
  have ht := q_mem (E:=E) (join_product (split_tail h) hx hy).1
  apply byContradiction
  intro w
  apply k
  intro n m a b
  apply byContradiction
  intro r
  apply w
  refine ⟨cp n m,?_⟩
  unfold F
  rw [hi_cp,lo_cp]
  exact (failed_spec _ _ _ _ _ _ _ _ _ _ _).mpr ⟨rest_Q (prefix_sub m) ht,a,b,r⟩
end Category
end IU8101.FO
