import IU13BSparseTranslated

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g)) (z₀ : Generic (tripleOrder A₀) (s₀.active g A₀))

open IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short


def Lookup (V : ZFCModel.{0}) (S R a F ρ : V.obj) :=
  ∀ c, V.mem c S → ∀ p, V.atPair ρ c p ↔ V.mem p R ∧
    ∃ u b d, V.atPair p a u ∧ interpret V F u = V.ordered b d ∧ V.sub c b

theorem lookup (V : ZFCModel.{0}) (S R a F : V.obj) : ∃ ρ, Lookup V S R a F ρ := by
  obtain ⟨H,t,m⟩ := ground_transitive_cover V R
  obtain ⟨_,w,u⟩ := Fragment.Read.evaluate t F
  have value {r v} (l : V.mem r R) (e : V.atPair r a v) :
      V.atPair w v (interpret V F v) := by
    have h := (Fragment.components t (t _ (t _ m _ l) _ e)).2
    rw [interpret,←(interprets _ _ _).choose_spec _ _ _ u h]
    exact (u.map.2 _ h).2
  obtain ⟨ρ,h⟩ := V.relate S R (push a (V.env w))
    (fun s => ∃ v b d, V.atPair (s 1) (s 2) v ∧
      (∃ y, V.atPair (s 3) v y ∧ y = V.ordered b d) ∧ V.sub (s 0) b) (by int16410)
  refine ⟨ρ,?_⟩
  intro c k p
  constructor
  · intro b
    obtain ⟨_,_,_,l,e⟩ := h.1 _ b
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    obtain ⟨v,s,d,j,⟨y,i,q⟩,z⟩ := (h.2 _ _ k l).mp b
    exact ⟨l,_,_,_,j,(map_at u.map (value l j)).symm.trans ((map_at u.map i).trans q),z⟩
  rintro ⟨l,v,b,d,j,y,z⟩
  exact (h.2 _ _ k l).mpr ⟨v,b,d,j,⟨_,value l j,y⟩,z⟩

end IU13B1.Sparse
