import ShuttleGeneric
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
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

theorem root_rel (V : ZFCModel.{0}) (Q₀ R₀ X : V.obj) :
    ∃ a, V.Rel R₀ X a (rootSlot V Q₀) := by
  obtain ⟨H,t,i⟩ := ground_transitive_cover V R₀
  obtain ⟨_,h,l⟩ := Read.evaluate t Q₀
  have edge (p v) (w : V.mem p R₀) (d : V.atPair p V.empty v) :
      V.atPair h v (interpret V Q₀ v) := by
    have z := (Fragment.components t (t _ (t _ i _ w) _ d)).2
    have q : V.app h v = interpret V Q₀ v := (interprets V Q₀ v).choose_spec _ _ _ l z
    exact q ▸ (l.map.2 _ z).2
  obtain ⟨a,k⟩ := V.relate R₀ X (push V.empty (V.env h))
    (fun s => ∃ v, V.atPair (s 0) (s 2) v ∧ V.atPair (s 3) v (s 1)) (by int16410)
  refine ⟨a,k.1,?_⟩
  intro p x w j
  apply (k.2 _ _ w j).trans
  constructor
  · rintro ⟨v,d,r⟩
    exact ⟨v,d,(map_at l.map (edge _ _ w d)).symm.trans (map_at l.map r)⟩
  rintro ⟨v,d,rfl⟩
  exact ⟨v,d,edge _ _ w d⟩

theorem root_visible [Countable V.obj] (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (z : Generic (tripleOrder W) I)
    (e : Inclusion V E) {B : E.obj} (w : Visible e B (rootPull V Q₀ R₀ I)) :
    ∃ F, Visible e F I := by
  obtain ⟨M⟩ := triple_presentation W
  obtain ⟨a,k⟩ := root_rel V Q₀ R₀ M.carrier
  obtain ⟨F,b⟩ := E.cut (e.j M.carrier) (push B (E.env (e.j a)))
    (fun s => ∃ p, E.mem p (s 1) ∧ E.atPair (s 2) p (s 0)) (by int16410)
  refine ⟨F,fun x => (b _).trans ?_⟩
  constructor
  · rintro ⟨v,p,h,l⟩
    obtain ⟨q,i,rfl⟩ := (w _).mp h
    obtain ⟨t,j,rfl⟩ := (e.members _ _).mp v
    exact ⟨t,i.2 _ ((k.2 _ _ i.1 j).mp ((e.graph _ _ _).mp l)),rfl⟩
  rintro ⟨t,i,rfl⟩
  obtain ⟨p,r,d⟩ := (root_table s m W).1 _ (z.valid _ i)
  have j := (M.valid _).mpr (z.valid _ i)
  refine ⟨(e.mem _ _).mpr j,e.j p,(w _).mpr ⟨p,⟨r,?_⟩,rfl⟩,
    (e.graph _ _ _).mpr ((k.2 _ _ r j).mpr d)⟩
  exact fun _ c => root_unique s r d c ▸ i

end IU13B2.Dyadic.InternalTree.Loom
