import RiseMarch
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
variable {h : V.obj}


def Guards (V : ZFCModel.{0}) (P L f g h : V.obj) :=
  ∀ n, V.mem n V.omega → ∃ R, Cut V P (V.app f (V.succ n)) R ∧
    Tracks V R L (V.app f (V.succ n)) (V.app g (V.succ n)) (V.app h n)

theorem guarded (it : Iteration V P L T D₀) (o : V.Ordinal J) (s : V.sub J V.omegaTwo)
    (z : Span V P L A J) (c : Retrieval V P L A) (a : V.mem P A)
    (r : V.Map w V.omega A) (b₀ : Tile V P L A J i b F) :
    ∃ B f g h, Trail V P L A J w f g h B ∧ Guards V P L f g h ∧
      V.app f V.empty = i ∧ V.app g V.empty = b ∧ V.app h V.empty = F := by
  obtain ⟨B,S,G',m,e,u⟩ := secure_path it o s z c a r b₀
  obtain ⟨_,d⟩ := V.relate V.omega V.omegaTwo (V.env G') (fun v =>
    ∃ x y t, V.atPair (v 2) (v 0) x ∧ Record V x (v 0) (v 1) y t) (by unfold Record; int16410)
  obtain ⟨_,l⟩ := V.relate V.omega P (V.env G') (fun v =>
    ∃ x y t, V.atPair (v 2) (v 0) x ∧ Record V x (v 0) y (v 1) t) (by unfold Record; int16410)
  obtain ⟨_,k⟩ := V.relate V.omega (V.power B) (V.env G') (fun v =>
    ∃ x y t, V.atPair (v 2) (v 0) x ∧ Record V x (v 0) y t (v 1)) (by unfold Record; int16410)
  obtain ⟨f,mf,ef⟩ := select d (by
    intro n v
    obtain ⟨_,_,_,t,_,j,_⟩ := (u _ v).1
    exact ⟨_,s _ j,_,_,_,(m.2 n v).2,t⟩)
  obtain ⟨g,mg,eg⟩ := select l (by
    intro n v
    obtain ⟨_,_,_,t,_,_,_,_,c₀,x,_⟩ := (u _ v).1
    exact ⟨_,((c₀ _).mp x.1).1,_,_,_,(m.2 n v).2,t⟩)
  obtain ⟨h,mh,eh⟩ := select k (by
    intro n v
    obtain ⟨_,_,_,t,j,_⟩ := (u _ v).1
    exact ⟨_,(V.laws.power_spec _ _).mpr j,_,_,_,(m.2 n v).2,t⟩)
  have read (n) (v : V.mem n V.omega) :
      Record V (V.app G' n) n (V.app f n) (V.app g n) (V.app h n) := by
    obtain ⟨_,xf,yf,a₀,t⟩ := ef n v
    obtain ⟨_,xg,yg,a₁,t₁⟩ := eg n v
    obtain ⟨_,xh,yh,a₂,t₂⟩ := eh n v
    have x : Record V (V.app G' n) n (V.app f n) xf yf := by rw [map_at m (x := n) a₀]; exact t
    have y : Record V (V.app G' n) n xg (V.app g n) yg := by rw [map_at m (x := n) a₁]; exact t₁
    have z' : Record V (V.app G' n) n xh yh (V.app h n) := by rw [map_at m (x := n) a₂]; exact t₂
    rw [←(record_uniq x y).2.2.1,←(record_uniq x z').2.2.2]
    exact x
  refine ⟨B,f,g,h,⟨mf,mg,mh,?_,?_⟩,?_,(record_uniq (read _ V.laws.infinity.1.1) e).2⟩
  · intro n v
    obtain ⟨_,_,_,t,_,j⟩ := (u _ v).1
    obtain ⟨_,rfl,rfl,rfl⟩ := record_uniq (read n v) t
    exact j
  · intro n v
    obtain ⟨_,_,_,t,j⟩ := march_step r (read _ v) (u _ v).2.1
    obtain ⟨_,rfl,rfl,rfl⟩ := record_uniq (read _ (V.laws.infinity.1.2 _ v)) t
    exact j
  intro n v
  obtain ⟨_,_,_,_,_,_,_,_,_,e₁,e₂,c',t⟩ := (u _ v).2.2
  obtain ⟨_,_,_,rfl⟩ := record_uniq (read _ v) e₁
  obtain ⟨_,rfl,rfl,_⟩ := record_uniq (read _ (V.laws.infinity.1.2 _ v)) e₂
  exact ⟨_,c',t⟩

end IU13B2.Dyadic.InternalTree.Rise
