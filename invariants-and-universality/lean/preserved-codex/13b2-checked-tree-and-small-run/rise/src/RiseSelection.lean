import RiseTrack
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

theorem select_screen (o : OrderOn V Q L) (o_valid : ∀ y, V.atPair L y b → V.mem y Q) (m : V.mem b Q)
    {R₀ : V.obj → V.obj → Prop} (r : V.Rel Q B R R₀)
    (total : ∀ y, V.mem y Q → V.atPair L y b →
      ∃ t d, V.mem t Q ∧ V.atPair L t y ∧ V.mem d B ∧ R₀ t d) :
    ∃ U F, Screen V Q L b U ∧ V.Map F U B ∧ ∀ t, V.mem t U → R₀ t (V.app F t) := by
  obtain ⟨Z,z⟩ := V.cut Q (push L (push b (V.env R)))
    (fun s => V.atPair (s 1) (s 0) (s 2) ∧ ∃ d, V.atPair (s 3) (s 0) d) (by int16410)
  change ∀ x, V.mem x Z ↔ V.mem x Q ∧ V.atPair L x b ∧ ∃ d, V.atPair R x d at z
  obtain ⟨C₁,h⟩ := V.relate Z Z (push Q (V.env L)) (fun s => Bank13B2.common V
    (s 2) (s 3) (s 0) (s 1)) (by unfold Bank13B2.common; int16410)
  change V.Rel Z Z C₁ (Bank13B2.common V Q L) at h
  obtain ⟨U,s,d,f⟩ := independent Z C₁ (by
    intro t u
    have b := ((z _).mp u).1
    exact (h.2 _ _ u u).mpr ⟨_,b,o.refl _ b,o.refl _ b⟩) (by
      intro t w kt kw l
      obtain ⟨_,b,g,q⟩ := (h.2 _ _ kt kw).mp l
      exact (h.2 _ _ kw kt).mpr ⟨_,b,q,g⟩)
  have sub : V.sub U Q := fun _ u => ((z _).mp (s _ u)).1
  obtain ⟨_,j⟩ := V.relate U B (V.env R) (fun e => V.atPair (e 2) (e 0) (e 1)) (by int16410)
  change V.Rel U B _ (V.atPair R) at j
  obtain ⟨F,g,v⟩ := select j (by
    intro t l
    obtain ⟨y,p⟩ := ((z _).mp (s _ l)).2.2
    obtain ⟨_,_,_,u,e⟩ := r.1 _ p
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact ⟨_,u,p⟩)
  refine ⟨U,F,⟨fun _ u => ((z _).mp (s _ u)).2.1,
    fun _ _ k j a => d _ _ k j ((h.2 _ _ (s _ k) (s _ j)).mpr a),?_⟩,g,
    fun _ u => (r.2 _ _ (sub _ u) (g.2 _ u).1).mp (v _ u)⟩
  intro y l
  obtain ⟨t,w,t₀,ty,n,a⟩ := total y ((o_valid y l)) l
  have t₁ := (z _).mpr ⟨t₀,o.transitive _ _ _ t₀ (o_valid y l) m ty l,w,(r.2 _ _ t₀ n).mpr a⟩
  obtain ⟨x,i,u⟩ := f _ t₁
  obtain ⟨p,p₀,px,pt⟩ := (h.2 _ _ (s _ i) t₁).mp u
  exact ⟨x,i,p,p₀,o.transitive _ _ _ p₀ t₀ (o_valid y l) pt ty,px⟩

end IU13B2.Dyadic.InternalTree.Rise
