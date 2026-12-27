import N8111Run

/-! Conditional uniqueness fixes the short history and the answer tree. The raw projection then forces every later letter. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Negative
universe u
variable {M : Model.{u}}
open Classical Fixed
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {B F G H J P Q R U W X a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


theorem run_plain {Y : M.obj} (r : Run T P k (depth T h) Y)
    (e : read M (projectionGraph T P k) Y = h) (l : n ≤ depth T h) :
    plain Y n = cut h n := by
  have q := plain_cut r.1 l
  rw [← project_read r,e] at q
  exact q.symm

theorem fixed_unique {Y Z : M.obj}
    (r : Run T P k (depth T h) Y) (s' : Run T P k (depth T h) Z)
    (e : read M (projectionGraph T P k) Y = h)
    (d : read M (projectionGraph T P k) Z = h)
    (sh : cut Y (reply k) = cut Z (reply k))
    (ans : carried T Y (finish k) = carried T Z (finish k)) : Y = Z := by
  apply r.1.extN s'.1
  intro i l
  rcases split_lt i (reply k) with j|j
  · rw [← cut_get Y j,sh,cut_get _ j]
  have later' : finish k ≤ S i := monoS j
  have eq := (run_plain r e (Sle.mpr l)).trans (run_plain s' d (Sle.mpr l)).symm
  have v : firstObj M (read M Y i.v) = firstObj M (read M Z i.v) := by
    rw [← plain_get Y (next i),eq,plain_get Z (next i)]
  have b : carried T Y (S i) = carried T Z (S i) := by
    rw [r.after (Sle.mpr l) later',s'.after (Sle.mpr l) later',eq,ans]
  rw [carried_s,carried_s] at b
  exact (letter_exact (r.1.2 _ l)).symm.trans
    (Eq.trans (by rw [v,b]) (letter_exact (s'.1.2 _ l)))

theorem Origin.unique (o : Origin c k s z a Q w f m b)
    (u : M.mem h T.nodes) (v : Below T b h) {Y : M.obj}
    (r : Run T P k (depth T h) Y) (e : read M (projectionGraph T P k) Y = h)
    (sh : cut Y (reply k) = w) (ans : carried T Y (finish k) = cert T b) :
    Y = word T k w b h :=
  fixed_unique r (o.run u v) e (o.projects u v) (sh.trans (o.short u v).1.symm)
    (ans.trans (o.carried_finish v).symm)

theorem Origin.truncate (o : Origin c k s z a Q w f m b)
    (u : M.mem g T.nodes) (v : Below T b g) (l : Below T g h) (a' : M.mem h T.nodes) :
    cut (word T k w b h) (depth T g) = word T k w b g := by
  have d := v.transitive l a'
  have r := o.run a' d
  have e := ll o.long v.1
  have s := r.shorten l.1
  have q : Agrees (cut (word T k w b h) (depth T g)) (word T k w b h) (depth T g) :=
    fun _ j => cut_get _ j
  apply o.unique u v s
  · rw [project_read s,agree_plain q (refl _),o.plain_eq a' d l.1,l.2]
  · rw [r.1.cut_cut (sub_of_le l.1) (ll (le_of_lt (later k)) e),(o.short a' d).1]
  rw [agree_carried q T e,o.carried_finish d]

end IU8111DC.TreeGame.Challenge.Negative
