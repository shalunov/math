import S8111Selected

/-! A total internal True strategy for this fixed stem. Earlier matching prefixes copy f. The fallback uses an internal well-order of the original alphabet. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Phase
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {B F G H L J P Q R U W X Y A D' a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


def Early (T : Tree M) (f h : M.obj) := Below T h f ∧ depth T h < depth T f

def chooseAt (T : Tree M) (P : M.obj) (k : N M) (s Q w f X t L h : M.obj) :=
  if Good T P k f Q X h then
    if Negative.Available T P k h then raw M s (noWord T P k w h)
    else if Positive.Clear T k X h then raw M s (yesWord T k Q X w h)
    else read M t h
  else if Early T f h then read M f (depth T h).v else select T L h

theorem earlyD (T : Tree M) (f : M.obj) (a : V C u) :
    D C (fun j => Early T f (u j)) :=
  (belowD T a (V.const f)).and ((depthD T a).lt (Num.const (depth T f)))

theorem chooseD (T : Tree M) (P : M.obj) (k : N M) (s Q w f X t L : M.obj) (a : V C u) :
    V C (fun j => chooseAt T P k s Q w f X t L (u j)) :=
  V.ite (goodD T P k f Q X a)
    (V.ite (availableD T P k a) (IU8111.fstD ((V.const s).rd (noD T P k w a)))
      (V.ite (Positive.clearD T k X a) (IU8111.fstD ((V.const s).rd (yesD T k Q X w a)))
        ((V.const t).rd a)))
    (V.ite (earlyD T f a)
      ((V.const f).rd (depthD T a).v) (selectD T L a))

def graph (T : Tree M) (P : M.obj) (k : N M) (s Q w f X t L : M.obj) :=
  draw M (turns T True M.omega) (chooseAt T P k s Q w f X t L)

theorem exact_graph (T : Tree M) (P : M.obj) (k : N M) (s Q w f X t L : M.obj) :
    Exact M (turns T True M.omega) (chooseAt T P k s Q w f X t L)
      (graph T P k s Q w f X t L) :=
  draw_spec _ (chooseD T P k s Q w f X t L (V.root M))

theorem early_legal (v : M.mem f T.nodes) (e : Early T f h) :
    OptionAt T h (read M f (depth T h).v) := by
  have a := finite_node (T:=T) v
  have r := a.split (sub_of_le (Sle.mpr e.2))
  rw [e.1.2] at r
  exact ⟨a.2 _ e.2,by rw [← r]; exact T.closed _ v _ (Sle.mpr e.2)⟩

structure Policy (c : ClosedPayoff T P) (k : N M) (s A z a Q w f B F X G t L J : M.obj) : Prop where
  setup : Setup c k s A z a Q w f B F X G t
  order : ∃ α, M.Ordinal α ∧ M.Map L T.alphabet α ∧ M.InjOn L T.alphabet
  exact : Exact M (turns T True M.omega) (chooseAt T P k s Q w f X t L) J
  legal : Strategy T True J

theorem Setup.build (d : Setup c k s A z a Q w f B F X G t) (ac : Brief824.Relative.choice M.toSets) :
    ∃ L, Policy c k s A z a Q w f B F X G t L (graph T P k s Q w f X t L) := by
  obtain ⟨α,r,L,p,i,_⟩ := ac T.alphabet
  have e := exact_graph T P k s Q w f X t L
  have legal (h) (v : M.mem h (turns T True M.omega)) :
      OptionAt T h (chooseAt T P k s Q w f X t L h) := by
    obtain ⟨node,o,_⟩ := (turns_iff _ _ _ _).mp v
    unfold chooseAt
    split
    next g =>
      have l := g.2.2.1
      obtain ⟨safe,pending,neg⟩ := g.exact d.region
      split
      next a => exact (d.locked_choice node g.2.1 l (neg.mpr a) o).1
      next a =>
        split
        next b => exact (d.safe_choice g.2.1 l (safe.mpr ⟨a,b⟩) o).1
        next b => exact (d.pending_choice (pending.mpr ⟨a,b⟩) l o).1
    split
    next t => exact early_legal (d.region.tree.sub _ d.stem) t
    exact (select_spec (T:=T) r p i node).1
  refine ⟨L,d,⟨α,r,p,i⟩,e,e.maps (fun h u => (legal h u).1),fun h u => ?_⟩
  rw [e.get u]
  exact (legal h u).2

end IU8111DC.TreeGame.Challenge.Phase
