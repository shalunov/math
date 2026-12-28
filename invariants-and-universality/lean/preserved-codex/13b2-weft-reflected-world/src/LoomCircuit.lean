import LoomSupport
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

/-- Internally indexed countable Boolean evaluation. Each node denies
all its child nodes and all the input bits linked to it. -/
def Circuit (V : ZFCModel.{0}) (A L R f : V.obj) :=
  Count V A ∧ V.Map f A R ∧ ∀ x y, V.mem x A → V.mem y A → V.atPair L x y →
    V.mem (V.app f y) (V.app f x)

def Downward (V : ZFCModel.{0}) (A L D : V.obj) :=
  V.sub D A ∧ ∀ x y, V.mem x D → V.mem y A → V.atPair L x y → V.mem y D

def Dark (V : ZFCModel.{0}) (A L K t F x : V.obj) :=
  (¬∃ n, V.mem n t ∧ V.atPair K x n) ∧
    ¬∃ y, V.mem y A ∧ V.atPair L x y ∧ V.mem y F

def Settled (V : ZFCModel.{0}) (A L K t D F : V.obj) :=
  Downward V A L D ∧ ∀ x, V.mem x D → (V.mem x F ↔ Dark V A L K t F x)

def Lit (V : ZFCModel.{0}) (A L K t x : V.obj) :=
  ∃ D F, Settled V A L K t D F ∧ V.mem x D ∧ V.mem x F

theorem dLit (V : ZFCModel.{0}) (a l k t x : Nat) :
    V.D (fun s => Lit V (s a) (s l) (s k) (s t) (s x)) := by
  unfold Lit Settled Downward Dark
  int16410

theorem bottom (w : Circuit V A L R f) (e : V.sub S A) (n : V.mem x S) :
    ∃ i, V.mem i S ∧ ∀ j, V.mem j A → V.atPair L i j → ¬ V.mem j S := by
  obtain ⟨B,b⟩ := V.cut R (push f (V.env S)) (fun s =>
    ∃ y, V.mem y (s 2) ∧ V.atPair (s 1) y (s 0)) (by int16410)
  change ∀ u, V.mem u B ↔ V.mem u R ∧ ∃ y, V.mem y S ∧ V.atPair f y u at b
  have t (u) (h : V.mem u S) : V.mem (V.app f u) B :=
    (b _).mpr ⟨(w.2.1.2 _ (e _ h)).1,u,h,(w.2.1.2 _ (e _ h)).2⟩
  obtain ⟨u,c,d⟩ := V.laws.foundation B (fun l => V.laws.empty_spec _ (l ▸ t x n))
  obtain ⟨_,i,m,p⟩ := (b u).mp c
  exact ⟨i,m,fun j a r k => d _ ((map_at w.2.1 p) ▸ w.2.2 _ _ (e i m) a r) (t _ k)⟩

theorem dark_congr {F' : V.obj} (u : ∀ y, V.mem y A → V.atPair L x y →
    (V.mem y F ↔ V.mem y F')) : Dark V A L K t F x ↔ Dark V A L K t F' x :=
  and_congr_right fun _ => not_congr <| exists_congr fun y =>
    and_congr_right fun a => and_congr_right fun l => u y a l

end IU13B2.Dyadic.InternalTree.Loom
