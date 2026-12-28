import WeftRootMarks
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}

theorem root_pass (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀)
    (M : Presentation (internalOrder s.it.orderOn)) (g : Generic (internalOrder s.it.orderOn) G)
    (a : Numbering V B k) (h : V.mem x (C V)) (b : V.mem y (C V))
    {t : (extension M g).obj} (d : (extension M g).mem t (C (extension M g)))
    (mark : ∀ n, V.mem n V.omega →
      ((extension M g).mem ((checkInclusion M g).j n) t ↔ rootMark V Q₀ R₀ G k n)) :
    let E := extension M g
    let e := checkInclusion M g
    rootValue V Q₀ R₀ G x y ↔ Pass E E.omega (C E) (e.j k) E.empty E.empty (e.j x) (e.j y) t := by
  intro E e
  obtain ⟨j,u,_,p⟩ := segment_inclusion M g s.site (s.before g)
  let l := checkInclusion s.site (s.before g)
  obtain ⟨W⟩ := stock_exists (s.world g)
  obtain ⟨_,_,_,tab,_,_⟩ := m.evaluated g W
  obtain ⟨z,c⟩ := active_tower s m M g j p W
  obtain ⟨i,r,S,v,H,w,q⟩ := realize_factor z c
  obtain ⟨u₀,_,c₀⟩ := record_series (W := refresh W (factor_first z))
    (m := real_assignment (factor_first z)) (factor_second z) w (a.up e)
  have k₀ : Trimmed E (e.j k) S t := by
    intro n
    have sub := (E.laws.power_spec _ _).mp d
    apply Iff.trans (show E.mem n t ↔ E.mem n E.omega ∧ E.mem n t from
      ⟨fun i => ⟨sub _ i,i⟩,And.right⟩)
    refine and_congr_right fun n₀ => ?_
    obtain ⟨d,m,rfl⟩ := (digit e _).mp n₀
    have s₀ := image_step j z i r w (l.j k) (l.j d)
    rw [u,u] at s₀
    exact (mark d m).trans ((marked_root s g W tab k d).symm.trans s₀)
  have cap := trim (a.up e) c₀ k₀
  rw [pass_iff cap]
  have value (y) (o : rootValue V Q₀ R₀ G x y) :
      E.atPair (i.j (Dyadic.F (factor_first z))) (e.j x) (e.j y) := by
    have z₀ := (i.graph _ _ _).mpr ((root_union s g W tab z x y).mp o)
    rw [r,r,u,u] at z₀
    exact z₀
  constructor
  · intro l
    exact ⟨(q.2.2.2 _ _ (value _ l)).2,fun b => (E.laws.empty_spec _ b).elim⟩
  rintro ⟨⟨n,i₀,y₀⟩,_⟩
  obtain ⟨t',_,o,_⟩ := root_total s m g h
  have e₀ := limit_at q.1 q.2.1 (old_real e h) (old_real e b) i₀ y₀
  have e₁ := map_at q.2.1.1 (q.2.2.2 _ _ (value t' o)).1
  exact e.inj _ _ (e₁.symm.trans e₀) ▸ o

end IU13B2.Dyadic.InternalTree.Loom
