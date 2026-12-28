import IU1077BridgeShadow
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G D : Type} [Group G] [Group D] {W : Alphabet G} {V : Alphabet D}
  {f : G →* D} {w : G} {C δ : ℕ}

variable {a b c d e l t p : G} {K : ℕ}

/-- A lift of a putative thick triangle. The three gaps are near
tracks, and t is the possibly distinct final lift of the initial vertex. -/
structure Detour (W : Alphabet G) (V : Alphabet D) (f : G →* D) (w : G) (C δ K : ℕ)
    (p a b c d e l t : G) : Prop where
  mark : W.d a p + W.d p b = W.d a b
  opt : W.d a b = V.d (f a) (f b)
  bc : W.Bridge w C δ b c
  cd : W.Remote V f p K c d
  de : W.Bridge w C δ d e
  el : W.Remote V f p K e l
  lt : W.Bridge w C δ l t
  close : f t = f a

def Shortest (W : Alphabet G) (V : Alphabet D) (f : G →* D) (w : G) (C δ K : ℕ)
    (p : G) (n m : ℕ) :=
  ∀ a b c d e l t, W.Detour V f w C δ K p a b c d e l t →
    n ≤ W.d a b + W.d c d + W.d e l ∧
    (W.d a b + W.d c d + W.d e l = n → m ≤ W.d a t)

theorem minimize_detour (h : W.Detour V f w C δ K p a b c d e l t) :
    ∃ a b c d e l t, W.Detour V f w C δ K p a b c d e l t ∧
      W.Shortest V f w C δ K p (W.d a b + W.d c d + W.d e l) (W.d a t) := by
  let A (n m : ℕ) := ∃ a b c d e l t, W.Detour V f w C δ K p a b c d e l t ∧
    W.d a b + W.d c d + W.d e l = n ∧ W.d a t = m
  have u : ∃ n, ∃ m, A n m := ⟨_,_,_,_,_,_,_,_,_,h,rfl,rfl⟩
  have v : ∃ m, A (Nat.find u) m := Nat.find_spec u
  obtain ⟨a,b,c,d,e,l,t,s,r,q⟩ := Nat.find_spec v
  refine ⟨_,_,_,_,_,_,_,s,?_⟩
  rw [q,r]
  intro a b c d e l t z
  exact ⟨Nat.find_min' u ⟨_,_,_,_,_,_,_,_,z,rfl,rfl⟩,
    fun j => Nat.find_min' v ⟨_,_,_,_,_,_,_,z,j,rfl⟩⟩

theorem closed_hexagon (pr : W.Projects V f) (hh : W.FourPoint δ) (line : W.LinearAxis w C)
    {M : ℕ} (diam : ∀ a x y : G, x ∈ track w a → y ∈ track w a → V.d (f x) (f y) ≤ M)
    (h : W.Detour V f w C δ (W.shade w C δ M) p a b c d e l a) : False := by
  have j : W.Bend p b a 0 := by
    have := h.mark
    unfold Bend
    rw [W.d_symm b p,W.d_symm b a]
    omega
  rcases W.split_bend c hh j with u|u
  · exact h.cd.far (V.from_end _ (shadow pr hh line diam h.bc u (by omega)).2).1
  rcases W.split_bend d hh u with v|v
  · exact remote_bend pr h.cd v (by unfold shade; omega)
  rcases W.split_bend e hh v with s|s
  · exact h.el.far (V.from_end _ (shadow pr hh line diam h.de s (by omega)).2).1
  rcases W.split_bend l hh s with r|r
  · exact remote_bend pr h.el r (by unfold shade; omega)
  exact h.el.far (V.from_end _ (shadow pr hh line diam h.lt r (by omega)).1).2

end
end IU1077.Alphabet
