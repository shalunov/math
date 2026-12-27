import IU11122ProjectedWordBits

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

/-- Membership in a cylinder is extension of a finite partial graph. -/
def Window (V : ZFCModel.{0}) (C d x : V.obj) :=
  ∃ e, V.atPair C x e ∧ V.sub d e

def SafeWindow (V : ZFCModel.{0}) (Y a d u : V.obj) :=
  ∀ y e f, V.mem y Y → y = V.ordered e f → V.sub d e → V.sub u f → V.mem y a

theorem window_iff (mc : V.Map C S K) (mx : V.mem x S) :
    Window V C d x ↔ V.sub d (V.app C x) := by
  constructor
  · rintro ⟨e,h,m⟩
    rw [map_at mc h]
    exact m
  exact fun m => ⟨_,(mc.2 _ mx).2,m⟩

theorem obs_window (sig : Sigma V.toSets S β) (mc : V.Map C S K)
    (pr : V.Product X Y T) (en : Enumerated V T) (sub : V.sub d T)
    (obs : ∀ i v, V.mem i X → V.mem v Y → Observed V S β (fun x => V.atPair (V.app C x) i v)) :
    Observed V S β (Window V C d) := by
  let R : GroundRelation V := fun s t x => V.mem t (s 0) → ∃ e, V.atPair (s 1) x e ∧ V.mem t e
  have dr : InternallyCodedRelation V R := by intro i t x; unfold R; int16410
  refine obs_congr (obs_all sig en dr (push d (V.env C)) ?_) ?_
  swap
  · intro x mx
    rw [window_iff mc mx]
    constructor
    · intro h t mt
      obtain ⟨e,edge,hit⟩ := h t (sub t mt) mt
      change V.atPair C x e at edge
      rw [map_at mc edge]
      exact hit
    exact fun h t _ mt => ⟨_,(mc.2 _ mx).2,h t mt⟩
  intro t mt
  obtain ⟨i,v,mi,mv,rfl⟩ := (pr _).mp mt
  apply obs_imp sig (V.mem (V.ordered i v) d)
  refine obs_congr (obs i v mi mv) ?_
  intro x mx
  constructor
  · exact fun hit => ⟨_,(mc.2 _ mx).2,hit⟩
  rintro ⟨e,edge,hit⟩
  rw [map_at mc edge]
  exact hit

theorem finite_window (pr : V.Product X Y T) (m : V.Map f X Y)
    (fin : FiniteSubset V.toSets u X) :
    ∃ d, FiniteSubset V.toSets d T ∧ V.sub d f ∧ ∀ e, V.sub d e → AgreeOn V u f e := by
  obtain ⟨d,md,eq⟩ := restrict_map m fin.1
  have sub : V.sub d f := by
    intro t mt
    obtain ⟨i,mi,rfl⟩ := md.1 _ mt
    rw [eq i mi]
    exact (m.2 _ (fin.1 _ mi)).2
  refine ⟨d,⟨?_,finite_graph fin.2 md⟩,sub,?_⟩
  · intro t mt
    obtain ⟨i,mi,rfl⟩ := md.1 _ mt
    exact (pr _).mpr ⟨_,_,fin.1 _ mi,(md.2 _ mi).1,rfl⟩
  intro e de i mi
  exact ⟨_,sub _ (md.2 _ mi).2,de _ (md.2 _ mi).2⟩

theorem obs_window_union (sig : Sigma V.toSets S β) (ea : Enumerated V A) (eb : Enumerated V B)
    (oc : ∀ d, V.mem d A → Observed V S β (Window V C d))
    (od : ∀ u, V.mem u B → Observed V S β (Window V D u)) (Y a : V.obj) :
    Observed V S β (fun x => ∃ d, V.mem d A ∧ ∃ u, V.mem u B ∧
      SafeWindow V Y a d u ∧ Window V C d x ∧ Window V D u x) := by
  let R : GroundRelation V := fun s d x => ∃ u, V.mem u (s 0) ∧
    SafeWindow V (s 1) (s 2) d u ∧ Window V (s 3) d x ∧ Window V (s 4) u x
  have dr : InternallyCodedRelation V R := by
    intro i d x
    unfold R SafeWindow Window
    int16410
  refine obs_some sig ea dr (push B (push Y (push a (push C (V.env D))))) ?_
  intro d md
  let U : GroundRelation V := fun s u x =>
    SafeWindow V (s 0) (s 1) (s 2) u ∧ Window V (s 3) (s 2) x ∧ Window V (s 4) u x
  have du : InternallyCodedRelation V U := by
    intro i u x
    unfold U SafeWindow Window
    int16410
  refine obs_some sig eb du (push Y (push a (push d (push C (V.env D))))) ?_
  intro u mu
  exact obs_and sig (obs_const sig _) (obs_and sig (oc d md) (od u mu))

end
end IU11122
