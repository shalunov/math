import LoomCompile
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
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


variable {I : Set V.obj} {Γ : V.obj} {θ ζ : Formula}

def Network (V : ZFCModel.{0}) (ζ : Formula) (Γ P b X Y T L : V.obj) :=
  (∀ i, V.mem i V.omega → (V.mem i X ↔ V.mem (V.app b i) P)) ∧
  (∀ i a, V.mem i V.omega → V.mem a V.omega →
    (V.atPair Y i a ↔ support V (V.app b i) (V.app b a))) ∧
  (∀ i a n j, V.mem i V.omega → V.mem a V.omega → V.mem n V.omega → V.mem j V.omega →
    (Wire V T i a n j ↔ ∃ x, V.atPair (V.app b i) (V.app b a) x ∧
      Yes V ζ Γ (V.app b a) x n (V.app b j))) ∧
  ∀ i j, V.mem i V.omega → V.mem j V.omega →
    (V.atPair L i j ↔ V.mem (V.app b i) P ∧ V.mem (V.app b j) P ∧
      ∃ a, support V (V.app b i) a ∧ early V (V.app b j) a)

def Connect (V : ZFCModel.{0}) (ζ : Formula) (Γ b u v : V.obj) :=
  ∃ i a n j p q α x, u = V.ordered i a ∧ v = V.ordered n j ∧ V.atPair b i p ∧
    V.atPair b j q ∧ V.atPair b a α ∧ V.atPair p α x ∧ Yes V ζ Γ α x n q

theorem network (ζ : Formula) (Γ P : V.obj) (m : V.Map b V.omega A) :
    ∃ X Y T L, Network V ζ Γ P b X Y T L := by
  obtain ⟨X,x⟩ := V.cut V.omega (push b (V.env P)) (fun s =>
    ∃ p, V.atPair (s 1) (s 0) p ∧ V.mem p (s 2)) (by int16410)
  obtain ⟨Y,y⟩ := V.relate V.omega V.omega (V.env b) (fun s =>
    ∃ p a, V.atPair (s 2) (s 0) p ∧ V.atPair (s 2) (s 1) a ∧ support V p a)
    (by unfold support; int16410)
  obtain ⟨W,w⟩ := V.cartesian V.omega V.omega
  have dc (i j k l : Nat) : V.D (fun s => Connect V ζ (s i) (s j) (s k) (s l)) := by
    obtain ⟨_,p⟩ := (show Uniform (fun M s => Connect M ζ (s i) (s j) (s k) (s l)) by
      unfold Connect
      repeat first | apply yesF | apply SyntaxAll.entryF | apply pairF | apply con | apply exF)
    exact ⟨_,p V⟩
  obtain ⟨T,t⟩ := V.relate W W (push Γ (V.env b)) (fun s => Connect V ζ (s 2) (s 3) (s 0) (s 1))
    (by apply dc)
  obtain ⟨L,l⟩ := V.relate V.omega V.omega (push b (V.env P)) (fun s =>
    ∃ p q, V.atPair (s 2) (s 0) p ∧ V.atPair (s 2) (s 1) q ∧ V.mem p (s 3) ∧ V.mem q (s 3) ∧
      ∃ a, support V p a ∧ early V q a) (by unfold early support; int16410)
  simp only [push,env] at x y t l
  refine ⟨X,Y,T,L,?_,?_,?_,?_⟩
  · intro i j
    rw [x,and_iff_right j]
    exact ⟨fun ⟨_,p,y⟩ => (map_at m p).symm ▸ y,fun e => ⟨_,(m.2 _ j).2,e⟩⟩
  · intro i a u v
    rw [y.2 _ _ u v]
    constructor
    · rintro ⟨_,_,p,q,o⟩
      rw [map_at m p,map_at m q]
      exact o
    exact fun o => ⟨_,_,(m.2 _ u).2,(m.2 _ v).2,o⟩
  · intro i a n j u v d e
    have k := t.2 _ _ ((product_entry w _ _).mpr ⟨u,v⟩) ((product_entry w _ _).mpr ⟨d,e⟩)
    constructor
    · rintro ⟨_,_,rfl,rfl,l⟩
      obtain ⟨_,_,_,_,_,_,_,x,i₀,j₀,p,q,a,w,h⟩ := k.mp l
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) i₀
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) j₀
      rw [map_at m p,map_at m q,map_at m a]
      exact ⟨x,w,h⟩
    rintro ⟨x,p,z⟩
    exact ⟨_,_,rfl,rfl,k.mpr ⟨_,_,_,_,_,_,_,_,rfl,rfl,(m.2 _ u).2,(m.2 _ e).2,(m.2 _ v).2,p,z⟩⟩
  intro i j u v
  rw [l.2 _ _ u v]
  constructor
  · rintro ⟨_,_,p,q,o⟩
    rw [map_at m p,map_at m q]
    exact o
  exact fun o => ⟨_,_,(m.2 _ u).2,(m.2 _ v).2,o⟩

end IU13B2.Dyadic.InternalTree.Loom
