import WeftNodePlan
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
variable {P₀ Q₁ : V.obj → Prop} {Φ : V.obj → V.obj → Prop}

def localRows (V : ZFCModel.{0}) (A L K : V.obj) :=
  ∀ i, V.mem i A → ∃ α B Y u, i = V.ordered α B ∧ V.sub Y A ∧ V.mem u (C V) ∧
    (∀ b D, V.atPair Y b D → V.mem b α) ∧ equation V (C V) Y u B ∧
    (∀ j, V.mem j A → (V.atPair L i j ↔ V.mem j Y)) ∧
    ∀ l, V.mem l V.omega → (V.atPair K i l ↔ V.mem l u)

theorem local_rows (m : V.Map f A U) (h : plan V A f) :
    ∃ L K, localRows V A L K := by
  obtain ⟨L,z⟩ := V.relate A A (V.env f)
    (fun s => wireRow V (s 2) (s 0) (s 1)) (by unfold wireRow; int16410)
  obtain ⟨K,v⟩ := V.relate A V.omega (V.env f)
    (fun s => keyRow V (s 2) (s 0) (s 1)) (by unfold keyRow; int16410)
  change V.Rel A A L (wireRow V f) at z
  change V.Rel A V.omega K (keyRow V f) at v
  refine ⟨L,K,?_⟩
  intro i b
  obtain ⟨α,B,Y,u,q,d,a,p,r,w⟩ := h _ b
  refine ⟨α,B,Y,u,q,a,p,r,w,?_,?_⟩
  · intro j k
    refine (z.2 _ _ b k).trans ⟨?_,fun l => ⟨_,_,u,(m.2 _ b).2,d,l⟩⟩
    rintro ⟨t,x,y,c,e,l⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (d.symm.trans ((map_at m c).trans e))
    exact l
  intro j k
  refine (v.2 _ _ b k).trans ⟨?_,fun l => ⟨_,Y,_,(m.2 _ b).2,d,l⟩⟩
  rintro ⟨t,x,y,c,e,l⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (d.symm.trans ((map_at m c).trans e))
  exact l

end IU13B2.Dyadic.InternalTree.Loom
