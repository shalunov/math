import WeftShortening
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

def diagonal (V : ZFCModel.{0}) : Inclusion V V where
  j := id
  inj := fun _ _ h => h
  members := fun _ _ => ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,k⟩ => k ▸ h⟩

theorem zero_map (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (g : Generic (internalOrder s.it.orderOn) G) :
    ∃ j : Inclusion (s.world g) V, (∀ x, j.j ((s.before g).name x) = interpret V Q₀ x) ∧
      (∀ x, j.j ((checkInclusion s.site (s.before g)).j x) = x) ∧
      ∀ x, (checkInclusion s.site (s.before g)).j (j.j x) = x := by
  have v : Visible (diagonal V) Q₀ (segment V G Q₀) := by
    intro p
    obtain ⟨x,b⟩ := (s.before g).nonempty
    have e : x = V.empty := null_unique s.it s.left b.2
    exact ⟨fun h => ⟨x,b,e.trans (null_unique s.it s.left h).symm⟩,
      fun ⟨y,l,t⟩ => by change y = p at t; exact t ▸ l.2⟩
  obtain ⟨j,h,t,_⟩ := embed_extension s.site (s.before g) v
  exact ⟨j,h,t,fun x => j.inj _ _ (t _)⟩

def rootLabel (V : ZFCModel.{0}) (Q₀ v x y : V.obj) :=
  ∃ b a, interpret V Q₀ v = V.ordered b a ∧ V.atPair b x y

def rootValue (V : ZFCModel.{0}) (Q₀ R₀ : V.obj) (G : Set V.obj) (x y : V.obj) :=
  ∃ p ∈ segment V G R₀, ∃ v, V.atPair p V.empty v ∧ rootLabel V Q₀ v x y

theorem root_label (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (g : Generic (internalOrder s.it.orderOn) G) (v x y : V.obj) :
    let W := s.world g
    let e := checkInclusion s.site (s.before g)
    rootLabel V Q₀ v x y ↔ ∃ b a, (s.before g).name v = W.ordered b a ∧ W.atPair b (e.j x) (e.j y) := by
  intro W e
  obtain ⟨j,h,t,l⟩ := zero_map s g
  constructor
  · rintro ⟨b,a,f,i⟩
    refine ⟨e.j b,e.j a,j.inj _ _ ?_,(e.graph _ _ _).mpr i⟩
    rw [h,f,j.ordered,t,t]
  rintro ⟨b,a,f,i⟩
  have k := (j.graph _ _ _).mpr i
  rw [t,t] at k
  exact ⟨j.j b,j.j a,(h _).symm.trans ((congrArg j.j f).trans (j.ordered b a)),k⟩

end IU13B2.Dyadic.InternalTree.Loom
