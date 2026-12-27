import R8111Stem

/-! Goals on the original tree restrict to the full-history residual without changing hits on any of its paths. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Reachability
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {r : Prop} {B L H R X Y G Q F f g h p s x y z α β : M.obj} {n m k : N M}


def goals (T : Tree M) (H : M.obj) := Chart.part M T.nodes (fun g => M.mem g H)

theorem goals_iff (T : Tree M) (H g : M.obj) :
    M.mem g (goals T H) ↔ M.mem g T.nodes ∧ M.mem g H :=
  Chart.part_spec ((V.root M).mem (V.const H)) g

theorem goals_sub (T : Tree M) (H : M.obj) : M.sub (goals T H) T.nodes :=
  fun _ h => ((goals_iff _ _ _).mp h).1

theorem hits_goals (v : Path T p) (H : M.obj) : Hits M (goals T H) p ↔ Hits M H p :=
  exists_congr fun i => (goals_iff _ _ _).trans (and_iff_right (v.2 i))

theorem residual_path (d : Challenge.Pruned T R) (a : M.mem f R) (p : M.obj) :
    Path (d.res a).tree p ↔ Challenge.Body T R p ∧ cut p (depth T f) = f :=
  ((d.res a).path_iff p).trans (Challenge.body_res (d.sub _ a) R p)

theorem residual_hit (d : Challenge.Pruned T R) (a : M.mem f R)
    (l : Reaches (d.res a).tree (goals (d.res a).tree H) r s) (b : Challenge.Body T R p)
    (e : cut p (depth T f) = f) (u : Follows M r s p) : Hits M H p := by
  have v := (residual_path d a p).mpr ⟨b,e⟩
  exact (hits_goals v H).mp (l p v u)

theorem residual_avoid (d : Challenge.Pruned T R) (a : M.mem f R)
    (q : Defense (d.res a).tree (goals (d.res a).tree H) r X Q)
    (b : Challenge.Body T Q p) :
    Challenge.Body T R p ∧ cut p (depth T f) = f ∧ ¬Hits M H p := by
  have v : Path (d.res a).tree p := ((d.res a).path_iff p).mpr
    ⟨b.1,fun n => q.pruned.sub _ (b.2 n)⟩
  obtain ⟨t,e⟩ := (residual_path d a p).mp v
  exact ⟨t,e,fun u => q.avoids p ⟨v,b.2⟩ ((hits_goals v H).mpr u)⟩

theorem residual_outside (d : Challenge.Pruned T R) (a : M.mem f R)
    (k : Stable (d.res a).tree (goals (d.res a).tree H) (firstSide (depth T f)) B F X G)
    (u : ¬M.mem M.empty X) :
    ∃ Q, Defense (d.res a).tree (goals (d.res a).tree H) (firstSide (depth T f)) X Q ∧
      Challenge.Second T f R Q ∧
      ∀ p, Challenge.Body T Q p →
        Challenge.Body T R p ∧ cut p (depth T f) = f ∧ ¬Hits M H p := by
  have q := k.outside (goals_sub _ _) u
  exact ⟨_,q,q.second d a,fun _ v => residual_avoid d a q v⟩

end IU8111DC.TreeGame.Reachability
