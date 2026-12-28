import RiseFaithful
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

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

open BinaryNames
variable {W' : ZFCModel.{0}} {F' : W'.obj} {e : Inclusion V W'}

theorem checked_image (M : Presentation O) (g : Generic O G) (w : Visible e F' G)
    (k : Checked V M.carrier x a) : interpret W' F' (e.j a) = e.j x := by
  obtain ⟨L,l,i⟩ := k
  obtain ⟨T,t,j⟩ := ground_transitive_cover V L
  have inside (b c) (u : V.atPair L b c) : V.mem b T ∧ V.mem c T :=
    Fragment.components t (t _ j _ u)
  obtain ⟨_,v,h⟩ := Read.evaluate (trans_image e t) F'
  obtain ⟨B,d⟩ := W'.cut (e.j T) (push (e.j T) (push (e.j L) (W'.env v)))
    (fun s => ∃ a b, W'.mem a (s 1) ∧ W'.atPair (s 2) (s 0) a ∧ W'.atPair (s 3) a b ∧ b ≠ s 0)
    (by int16410)
  change ∀ s, W'.mem s B ↔ W'.mem s (e.j T) ∧ ∃ a b, W'.mem a (e.j T) ∧
    W'.atPair (e.j L) s a ∧ W'.atPair v a b ∧ b ≠ s at d
  have val (b c) (u : V.atPair L b c) :
      W'.atPair v (e.j c) (interpret W' F' (e.j c)) := by
    have m := (e.mem _ _).mpr (inside _ _ u).2
    rw [interpret,←(interprets _ _ _).choose_spec _ _ _ h m]
    exact (h.map.2 _ m).2
  have bad (b c) (u : V.atPair L b c) (n : interpret W' F' (e.j c) ≠ e.j b) :
      W'.mem (e.j b) B := (d _).mpr ⟨(e.mem _ _).mpr (inside _ _ u).1,_,_,
        (e.mem _ _).mpr (inside _ _ u).2,(e.graph _ _ _).mpr u,val _ _ u,n⟩
  by_contra n
  obtain ⟨z,m,min⟩ := W'.laws.foundation B (fun r => W'.laws.empty_spec _ (r ▸ bad _ _ i n))
  obtain ⟨b,_,_,c,s,u,r⟩ := (d _).mp m
  obtain ⟨y,_,rfl⟩ := (e.members _ _).mp b
  obtain ⟨f,_,rfl⟩ := (e.members _ _).mp c
  have a' := (e.graph _ _ _).mp s
  have step (y' f') (i' : V.mem y' y) (p : V.atPair L y' f') :
      interpret W' F' (e.j f') = e.j y' := Classical.byContradiction fun b =>
    min _ ((e.mem _ _).mpr i') (bad _ _ p b)
  apply r
  rw [←map_at h.map u,map_at h.map (val _ _ a')]
  apply W'.laws.ext
  intro v'
  rw [visible_members w,e.members]
  constructor
  · rintro ⟨f',⟨p,_,b'⟩,rfl⟩
    obtain ⟨y',i',j'⟩ := (l _ _ a').2 _ _ b'
    exact ⟨_,i',(step y' f' i' j').symm⟩
  rintro ⟨y',i',rfl⟩
  obtain ⟨f',j',k'⟩ := (l _ _ a').1 _ i'
  obtain ⟨p,m'⟩ := g.nonempty
  exact ⟨f',⟨p,m',k' p ((M.valid _).mpr (g.valid _ m'))⟩,step _ _ i' j'⟩

end IU13B2.Dyadic.InternalTree.Rise
