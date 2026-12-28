import RiseNormalize
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax

def PickLast (V : ZFCModel.{0}) (R L A a p t v : V.obj) :=
  ∃ r, V.atPair L r p ∧ Bank13B2.Prefix V r a t ∧ V.atPair r a v ∧ Reading.Master V R L A r

theorem dPick (V : ZFCModel.{0}) (R L A a p t v : Nat) :
    V.D (fun s => PickLast V (s R) (s L) (s A) (s a) (s p) (s t) (s v)) := by
  have m (i j k x : Nat) : V.D (fun s => Reading.Master V (s i) (s j) (s k) (s x)) := by
    obtain ⟨_,h⟩ := masterF i j k x
    exact ⟨_,h V⟩
  unfold PickLast Bank13B2.Prefix
  repeat first | apply m | apply D.atPair | apply D.atom | apply D.orderedEq
               | apply D.iff | apply D.every | apply D.both | apply D.some

theorem strengthen_master (o : OrderOn V Q L) (m : Reading.Master V Q L A b)
    (i : V.mem t Q) (e : V.atPair L t b) : Reading.Master V Q L A t :=
  ⟨i,fun _ j k _ r u => m.2 _ j k _ r (o.transitive _ _ _ r i m.1 u e)⟩

theorem front (o : OrderOn V Q L) (e : Restricted V L Q E)
    (u : Lift V Q R L a A) (i : V.mem p R) (j : V.mem p A) (l : Bank13B2.Prefix V p a x)
    (b₀ : Reading.Master V Q L A b) (x₀ : V.mem x Q) (bx : V.atPair L b x) :
    ∃ U B F, Screen V Q E b U ∧ V.Map F U B ∧
      ∀ t, V.mem t U → PickLast V R L A a p t (V.app F t) := by
  obtain ⟨Z,z⟩ := V.cut Q (push E (push b (push R (push L (push A (push a (V.env p)))))))
    (fun s => V.atPair (s 1) (s 0) (s 2) ∧ ∃ v,
      PickLast V (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) v)
    (by apply D.both; apply D.atPair; apply D.some; apply dPick)
  change ∀ t, V.mem t Z ↔ V.mem t Q ∧ V.atPair E t b ∧ ∃ v, PickLast V R L A a p t v at z
  obtain ⟨C₁,h⟩ := V.relate Z Z (push Q (V.env E)) (fun s => Bank13B2.common V
    (s 2) (s 3) (s 0) (s 1)) (by unfold Bank13B2.common; int16410)
  change V.Rel Z Z C₁ (Bank13B2.common V Q E) at h
  obtain ⟨U,s,d,r⟩ := independent Z C₁ (by
    intro t m
    have b := ((z _).mp m).1
    have n := (e _ _).mpr ⟨b,b,o.refl _ b⟩
    exact (h.2 _ _ m m).mpr ⟨_,b,n,n⟩) (by
      intro t w kt kw l
      obtain ⟨_,b,g,f⟩ := (h.2 _ _ kt kw).mp l
      exact (h.2 _ _ kw kt).mpr ⟨_,b,f,g⟩)
  obtain ⟨_,a₀⟩ := V.relate U (children V (V.sUnion R))
    (push R (push L (push A (push a (V.env p)))))
    (fun s => PickLast V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1)) (by apply dPick)
  change V.Rel U (children V (V.sUnion R)) _ (PickLast V R L A a p) at a₀
  obtain ⟨F,t,w⟩ := select a₀ (by
    intro y m
    obtain ⟨v,g⟩ := ((z _).mp (s _ m)).2.2
    obtain ⟨d₀,g₀,g₁,b',n⟩ := g
    exact ⟨v,(V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr ⟨_,n.1,b'⟩,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,d₀,g₀,g₁,b',n⟩)
  refine ⟨U,_,F,⟨fun _ k => ((z _).mp (s _ k)).2.1,
    fun _ _ k m g => d _ _ k m ((h.2 _ _ (s _ k) (s _ m)).mpr g),?_⟩,t,w⟩
  intro y yb
  obtain ⟨m,_,g⟩ := (e _ _).mp yb
  obtain ⟨q,v,w,_,qp,pr,v₀,vy,qw,a₁⟩ := u p x y i j l (o.transitive _ _ _ m b₀.1 x₀ g bx)
    (strengthen_master o b₀ m g)
  have vz := (z _).mpr ⟨v₀,(e _ _).mpr ⟨v₀,b₀.1,o.transitive _ _ _ v₀ m b₀.1 vy g⟩,w,q,qp,pr,qw,a₁⟩
  obtain ⟨t,m₀,k⟩ := r v vz
  obtain ⟨l,l₀,lt,lv⟩ := (h.2 _ _ (s _ m₀) vz).mp k
  exact ⟨_,m₀,_,l₀,(e _ _).mpr ⟨l₀,m,o.transitive _ _ _ l₀ v₀ m ((e _ _).mp lv).2.2 vy⟩,lt⟩

end IU13B2.Dyadic.InternalTree.Rise
