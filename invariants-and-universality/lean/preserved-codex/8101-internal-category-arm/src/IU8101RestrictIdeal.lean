import IU8101Subproduct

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

namespace Restriction
variable (r : Restriction M X Dm C R U Y D)
include r

theorem thin_restrict (a : M.sub I (initial M n.v)) (t : (space M X Dm C I).Thin P) :
    (space M Y Dm D I).Thin P := by
  let B := space M X Dm C I
  let T := space M Y Dm D I
  have k : M.sub I M.omega := fun _ h => prefix_sub n _ (a _ h)
  have p : B.Valid := ⟨k,R,r.original⟩
  have q : T.Valid := ⟨k,R,r.codes⟩
  intro b
  have z := r.larger k _ (q.point b)
  have o := (p.near_open z (S (lo b))).inter (r.within_open a) p
  obtain ⟨c,_,h⟩ := o.basis p z ⟨p.diag z _,r.centers I b⟩
  obtain ⟨e,l,w⟩ := t c
  have y := r.smaller k (p.point e) (h _ (p.point e) (l _ (p.point e) (p.basic e))).2
  obtain ⟨j,_,v⟩ := (q.near_open y (S (lo e))).basis q y (q.diag y _)
  refine ⟨j,fun x hx g => ?_,fun x hx g => w _ (r.larger k x hx) (v _ hx g)⟩
  exact (h x (r.larger k x hx) (l x (r.larger k x hx) (v x hx g))).1

theorem small_restrict (ad : AD M) (a : M.sub I (initial M n.v))
    (t : (space M X Dm C I).Small P) : (space M Y Dm D I).Small P := by
  have k : M.sub I M.omega := fun _ h => prefix_sub n _ (a _ h)
  have p : (space M X Dm C I).Valid := ⟨k,R,r.original⟩
  obtain ⟨G,_,h,v⟩ := (small_cover p).mp t
  have d : IU8111DC.FamilyD (M:=M) (fun i x => M.mem x (read M G i.v)) :=
    fun j u => u.mem ((V.const G).rd j.v)
  exact (small_countable ad d (fun i => (r.thin_restrict a (h i).2.2).small
    (fun u => d (Num.const _) u))).mono (fun x hx g => v _ (r.larger k x hx) g)

theorem small_cylinder (ad : AD M) (a : M.sub I (initial M n.v))
    (t : (space M X Dm C I).Small P) : (full M Y Dm D).Small (fun z => P (rest M I z)) := by
  obtain ⟨_,s⟩ := splitting r.codes (I:=I) (fun _ h => prefix_sub n _ (a _ h))
  exact projection s ad (r.small_restrict ad a t)

omit r in
theorem dense_subproduct (r : Restriction M X Dm C R U Y D) (ad : AD M) (k : M.sub I M.omega) :
    (space M Y Dm D I).Small (fun x => ¬ Within M I U x) := by
  let T := space M Y Dm D I
  have q : T.Valid := ⟨k,R,r.codes⟩
  let F := fun (i : N M) z => M.mem i.v I ∧ ¬ M.mem (read M z i.v) (read M U i.v)
  have d : IU8111DC.FamilyD F := fun j v => (j.v.mem (V.const I)).and
    ((v.rd j.v).mem ((V.const U).rd j.v)).neg
  have t (i) : T.Thin (F i) := by
    intro a
    by_cases hi : M.mem i.v I
    · have x := r.larger k _ (q.point a)
      have hx := coord (B:=space M X Dm C I) x hi
      obtain ⟨n,v⟩ := (r.rows.2 i).2.1 _ hx (r.centers I a i hi)
      let m := plus (S i) n
      have o := (q.ball_open a).inter (q.near_open (q.point a) m) q
      obtain ⟨b,_,e⟩ := o.basis q (q.point a) ⟨q.basic a,q.diag (q.point a) m⟩
      refine ⟨b,fun z hz h => (e _ hz h).1,fun z hz h w => w.2 ?_⟩
      have hy := coord (B:=space M X Dm C I) (r.larger k _ hz) hi
      exact v _ hy ((r.original.atCoord i).dist.antitone hx hy (leQ _ _)
        ((e _ hz h).2 i hi (Sle.mp (leP _ _))))
    exact ⟨a,T.ref_self _,fun _ _ _ h => hi h.1⟩
  apply (small_countable ad d (fun i => (t i).small (fun v => d (Num.const _) v))).mono
  exact fun z _ g => byContradiction fun e => g fun i hi =>
    byContradiction fun h => e ⟨i,hi,h⟩
end Restriction
end Category
end IU8101.FO
