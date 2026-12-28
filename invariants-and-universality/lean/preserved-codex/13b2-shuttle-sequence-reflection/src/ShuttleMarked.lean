import ShuttleUniqueAddress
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

theorem ord_roster (V : ZFCModel.{0}) (T : V.obj) :
    ∃ α g, V.Ordinal α ∧ V.Map g α T ∧ V.Onto g α T := by
  obtain ⟨α,o,f,m,i,a⟩ := V.laws.choice T
  obtain ⟨g,b⟩ := V.relate α T (V.env f) (fun s => V.atPair (s 2) (s 1) (s 0)) (by int16410)
  change V.Rel α T g (fun u t => V.atPair f t u) at b
  obtain ⟨w,u⟩ := b.map (by
    intro y l
    obtain ⟨x,p,rfl⟩ := a _ l
    exact ⟨x,p,(m.2 _ p).2,fun _ q e => i _ _ q p (map_at m e)⟩)
  exact ⟨α,g,o,w,fun x p => ⟨_,(m.2 _ p).1,i _ _ (w.2 _ (m.2 _ p).1).1 p
    (map_at m (u _ (m.2 _ p).1))⟩⟩

structure Marked (V : ZFCModel.{0}) (α X R β₀ f B T g x : V.obj) : Prop where
  addresses : Tape V α X R β₀ f
  bounded : V.sub B β₀
  trans : V.isTrans T
  root : V.mem x T
  map : V.Map g α T
  total : V.Onto g α T
  bit : ∀ i j, V.mem i α → V.mem j α →
    (V.mem (V.app f (V.ordered i j)) B ↔ V.mem (V.app g i) (V.app g j) ∨
      (i = j ∧ V.app g i = x))

theorem encode_root (V : ZFCModel.{0}) (x : V.obj) :
    ∃ α X R β₀ f B T g, Marked V α X R β₀ f B T g x := by
  obtain ⟨T,t,k⟩ := ground_transitive_cover V x
  obtain ⟨α,g,o,m,l⟩ := ord_roster V T
  obtain ⟨X,R,Y,f,d⟩ := tape_exists o
  obtain ⟨B,w⟩ := V.cut Y (push f (push g (V.env x))) (fun s =>
    ∃ a i j u v, V.atPair (s 1) a (s 0) ∧ a = V.ordered i j ∧ V.atPair (s 2) i u ∧
      V.atPair (s 2) j v ∧ (V.mem u v ∨ (i = j ∧ u = s 3))) (by int16410)
  change ∀ y, V.mem y B ↔ V.mem y Y ∧ ∃ a i j u v, V.atPair f a y ∧ a = V.ordered i j ∧
    V.atPair g i u ∧ V.atPair g j v ∧ (V.mem u v ∨ (i = j ∧ u = x)) at w
  refine ⟨α,X,R,Y,f,B,T,g,d,fun _ p => ((w _).mp p).1,t,k,m,l,?_⟩
  intro i j p q
  have r := (d.square.2.1 _).mpr ⟨i,j,p,q,rfl⟩
  rw [w]
  refine ⟨?_,fun e => ⟨(d.map.2 _ r).1,_,i,j,_,_,(d.map.2 _ r).2,rfl,
    (m.2 _ p).2,(m.2 _ q).2,e⟩⟩
  rintro ⟨_,_,i',j',_,_,a,rfl,h,b,e⟩
  have eq := d.inj _ _ (pair_domain d.map a).1 r (map_at d.map a)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  rwa [map_at m h,map_at m b]

end IU13B2.Dyadic.InternalTree.Loom
