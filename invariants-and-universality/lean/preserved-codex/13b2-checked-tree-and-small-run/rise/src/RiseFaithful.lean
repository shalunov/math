import RiseConcord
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

theorem follows_in (t : V.isTrans T) (h : V.mem x T) (m : Follows V G x y) :
    V.mem y T := by
  obtain ⟨p,_,l⟩ := m
  exact Read.stays (F := V.singleton p) t h ⟨p,(V.laws.pair_spec _ _ _).mpr (.inl rfl),l⟩

theorem faithful (M : Presentation O) (g : Generic O G) (w : Visible e F' G) (x y : V.obj) :
    interpret W' F' (e.j x) = interpret W' F' (e.j y) ↔ g.name x = g.name y := by
  obtain ⟨T,t,i,j⟩ := two_in (V := V) (a := x) (b := y)
  obtain ⟨D,r⟩ := quotient_graph M g w T
  have z := trans_image e t
  obtain ⟨_,v,h⟩ := Read.evaluate z F'
  obtain ⟨B,d⟩ := W'.cut (e.j T) (push (e.j T) (push v (W'.env D)))
    (fun s => ∃ b, W'.mem b (s 1) ∧ ¬ ((∃ u, W'.atPair (s 2) (s 0) u ∧ W'.atPair (s 2) b u) ↔
       W'.atPair (s 3) (s 0) b)) (by int16410)
  change ∀ a, W'.mem a B ↔ W'.mem a (e.j T) ∧ ∃ b, W'.mem b (e.j T) ∧
    ¬ ((∃ u, W'.atPair v a u ∧ W'.atPair v b u) ↔ W'.atPair D a b) at d
  have test (a b) (s : V.mem a T) (u : V.mem b T) :
      ((∃ w, W'.atPair v (e.j a) w ∧ W'.atPair v (e.j b) w) ↔ W'.atPair D (e.j a) (e.j b)) ↔
        (interpret W' F' (e.j a) = interpret W' F' (e.j b) ↔ g.name a = g.name b) := by
    have p := (e.mem _ _).mpr s
    have q := (e.mem _ _).mpr u
    rw [r _ _ s u,interpret,interpret,←(interprets _ _ _).choose_spec _ _ _ h p,
      ←(interprets _ _ _).choose_spec _ _ _ h q]
    apply iff_congr _ Iff.rfl
    constructor
    · rintro ⟨_,a,b⟩
      exact (map_at h.map a).trans (map_at h.map b).symm
    intro m
    exact ⟨_,(h.map.2 _ p).2,m.symm ▸ (h.map.2 _ q).2⟩
  by_contra n
  obtain ⟨b,b₀,min⟩ := raw_name_minimal z (B := B) (fun _ i => ((d _).mp i).1)
    ⟨_,(d _).mpr ⟨(e.mem _ _).mpr i,_,(e.mem _ _).mpr j,fun k => n ((test _ _ i j).mp k)⟩⟩
  obtain ⟨a,_,b₁,fail⟩ := (d _).mp b₀
  obtain ⟨x',u,rfl⟩ := (e.members _ _).mp a
  obtain ⟨y',s,rfl⟩ := (e.members _ _).mp b₁
  apply fail
  apply (test _ _ u s).mpr
  apply same_children M g w
  intro c f l k
  have y₀ := follows_in t s k
  have x₀ := follows_in t u l
  apply (test _ _ x₀ y₀).mp
  exact Classical.byContradiction fun ne => min _ ((d _).mpr
    ⟨(e.mem _ _).mpr x₀,_,(e.mem _ _).mpr y₀,ne⟩)
    (Read.falls ((live_image w _ _).mpr ⟨_,l,rfl⟩))

end IU13B2.Dyadic.InternalTree.Rise
