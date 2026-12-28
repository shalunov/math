import RiseSecure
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
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}

theorem secure_path (it : Iteration V P L T D₀) (o : V.Ordinal J) (s : V.sub J V.omegaTwo)
    (z : Span V P L A J) (c : Retrieval V P L A) (a : V.mem P A)
    (r : V.Map w V.omega A) (b₀ : Tile V P L A J i b F) :
    ∃ B S g, V.Map g V.omega S ∧ Record V (V.app g V.empty) V.empty i b F ∧
      ∀ n, V.mem n V.omega →
        (∃ j q U, Record V (V.app g n) n j q U ∧ V.sub U B ∧ Tile V P L A J j q U) ∧
        Secure V P L J w (V.app g n) (V.app g (V.succ n)) := by
  obtain ⟨B₁,p⟩ := V.cartesian P P
  let B := V.sUnion (V.pair F B₁)
  obtain ⟨S,h⟩ := registry V P L A J B
  obtain ⟨_,u⟩ := V.relate S S (push P (push L (push J (V.env w))))
    (fun e => Secure V (e 2) (e 3) (e 4) (e 5) (e 0) (e 1)) (by apply dSecure)
  change V.Rel S S _ (Secure V P L J w) at u
  obtain ⟨f,m,d⟩ := select u (by
    intro x y
    obtain ⟨n,_,_,_,k,v,_,l⟩ := (h _).mp y
    obtain ⟨j,q,C₁,k₀,k₁,k₂,R,rr,tt⟩ := secure_step it o s z c a (r.2 _ v).1 l p
    let y₀ := V.ordered (V.succ n) (V.ordered j (V.ordered q C₁))
    have g : Record V y₀ (V.succ n) j q C₁ := ⟨_,_,rfl,rfl,rfl⟩
    have b : V.sub C₁ B := fun _ e => (union_iff _ _ _ _).mpr (.inr (k₀ _ e))
    exact ⟨_,(h _).mpr ⟨_,_,_,_,g,V.laws.infinity.1.2 _ v,b,k₁⟩,
      ⟨_,_,_,_,_,_,_,_,_,k,g,rfl,(r.2 _ v).2,k₂⟩,_,_,_,_,_,_,_,_,_,k,g,rr,tt⟩)
  let x := V.ordered V.empty (V.ordered i (V.ordered b F))
  have y : Record V x V.empty i b F := ⟨_,_,rfl,rfl,rfl⟩
  have start := (h x).mpr ⟨_,_,_,_,y,V.laws.infinity.1.1,fun _ e => (union_iff _ _ _ _).mpr (.inl e),b₀⟩
  obtain ⟨g,v,n⟩ := V.iterate m start
  have first : Record V (V.app g V.empty) V.empty i b F := by rwa [map_at v n.1]
  have move (l) (k : V.mem l V.omega) : Secure V P L J w (V.app g l) (V.app g (V.succ l)) := by
    rw [V.run_eval m v n _ k]
    exact d _ (v.2 _ k).1
  have track : ∀ l, V.mem l V.omega → ∃ t j q U, V.atPair g l t ∧ Record V t l j q U := by
    refine V.induct (V.env g) (fun e => ∃ t j q U, V.atPair (e 1) (e 0) t ∧ Record V t (e 0) j q U)
      (by unfold Record; int16410) ⟨_,_,_,_,n.1,y⟩ ?_
    rintro l k ⟨t,j,q,U,e,h₀⟩
    change V.atPair g l t at e
    have a₀ : Record V (V.app g l) l j q U := by rw [map_at v e]; exact h₀
    obtain ⟨_,_,_,t₀,_⟩ := march_step r a₀ (move _ k).1
    exact ⟨_,_,_,_,(v.2 _ (V.laws.infinity.1.2 _ k)).2,t₀⟩
  refine ⟨B,S,g,v,first,fun l k => ⟨?_,move l k⟩⟩
  obtain ⟨_,_,_,_,e,h₀⟩ := track l k
  obtain ⟨_,_,_,_,f,_,j,u⟩ := (h _).mp (v.2 _ k).1
  rw [←map_at v e] at h₀
  obtain ⟨rfl,rfl,rfl,rfl⟩ := record_uniq h₀ f
  exact ⟨_,_,_,f,j,u⟩

end IU13B2.Dyadic.InternalTree.Rise
