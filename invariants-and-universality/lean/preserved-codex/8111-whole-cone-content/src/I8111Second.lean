import I8111Route

/-! A total and causal False strategy on every original legal node. The test on the proposed move handles histories irrelevant to an adhering play. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.One
universe u
variable {M : Model.{u}}
open Classical Phase Reachability
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T : Tree M} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}
variable {E K V' Z : M.obj}


def headTable (c : ClosedPayoff T P) (k : N M) (s : M.obj) := trim (arena c k) False s (finish k)
def window (c : ClosedPayoff T P) (k : N M) (s : M.obj) (n : N M) := trim (arena c k) False s (S n)

def action (c : ClosedPayoff T P) (k : N M) (L K s h : M.obj) :=
  if depth T h ≤ ask k then raw M s (read M (inverseGraph T k) h)
  else
    let x := route T P k L K (headTable c k s) (window c k s (depth T h)) h
    if OptionAt T h x then x else select T L h

theorem code (c : ClosedPayoff T P) (k : N M) (L K : M.obj) (a : V C u) (b : V C v) :
    V C (fun i => action c k L K (u i) (v i)) :=
  let l := depthD T b
  let e := trimD (arena c k) False a (Num.const (finish k))
  let x := routeD T P k L K e (trimD (arena c k) False a l.s) b
  V.ite (l.le (Num.const _)) (IU8111.fstD (a.rd ((V.const _).rd b)))
    (V.ite (optionD T b x) x (selectD T L b))

theorem causal (o : Zero.Ordered T L) (c : ClosedPayoff T P) (k : N M) (K : M.obj) :
    Zero.Causal (arena c k) T False (action c k L K) := by
  refine ⟨fun a b => code c k L K a b,?_,?_⟩
  · intro s h v t
    obtain ⟨a,r,_⟩ := (turns_iff _ _ _ _).mp t
    unfold action
    split
    next l => exact (Zero.short_step v a r l).1
    dsimp only
    split
    next e => exact e
    obtain ⟨_,d,m,j⟩ := o
    exact (select_spec (T:=T) d m j a).1
  intro s h n v t
  obtain ⟨a,r,l⟩ := (turns_iff _ _ _ _).mp t
  change depth T h < n at l
  unfold action
  split
  next b =>
    have d := (slice_iff _ _ _).mpr ⟨a,b⟩
    have j := fixing c k
    have u : M.mem (read M (inverseGraph T k) h) (turns (arena c k) False n.v) := by
      rw [turns_iff,j.length _ d]
      exact ⟨((slice_iff _ _ _).mp (j.backward.2 _ d)).1,r,l⟩
    unfold Phase.raw
    rw [trim_get _ u]
  next b =>
    have i : ask k < depth T h := (split_lt _ _).resolve_right b
    have w : finish k ≤ n := ll (monoS (Sle.mpr i)) (Sle.mpr l)
    rw [headTable,window,Legal.trim_trim v (down n) w,Legal.trim_trim v (down n) (Sle.mpr l)]
    rfl

structure Adheres (c : ClosedPayoff T P) (k : N M) (L K s p : M.obj) : Prop where
  strategy : Strategy (arena c k) False s
  path : Path T p
  law : Zero.Responds M False (action c k L K) s p

theorem Adheres.early (d : Adheres c k L K s p) :
    Obeys (M:=M) False s (read M (inverseGraph T k) (cut p (ask k))) (ask k).v := by
  apply Zero.prior d.strategy d.path
  intro i b o
  rw [d.law i o,action,ite_eq_left (show depth T (cut p i) ≤ ask k by rw [d.path.depth_eq]; exact le_of_lt b)]

theorem Adheres.use (d : Adheres c k L K s p) (l : reply k ≤ n) (r : Turn False n)
    (e : route T P k L K (headTable c k s) (window c k s n) (cut p n) = x)
    (a : OptionAt T (cut p n) x) : read M p n.v = x := by
  rw [d.law n r,action,d.path.depth_eq,ite_eq_right (fun b : n ≤ ask k => nlt b (Sle.mp l))]
  dsimp only
  rw [e,ite_eq_left a]

end IU8111DC.TreeGame.Challenge.One
