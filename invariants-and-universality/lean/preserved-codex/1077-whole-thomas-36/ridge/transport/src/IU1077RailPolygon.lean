import IU1077RailShadows
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin.Marking
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {W : Alphabet G} {δ m : ℕ} {t : G} (A : Marking W δ m t)

open Alphabet
variable {E : Type} [Group E] {f : G →* E} {V : Alphabet E}
  (pr : W.Projects V f) (ft : f t = 1) (hm : 0 < m)
variable {a b c d e l z p : G} {K : ℕ}

/-- Three lifted geodesics separated by gaps on translated mixed-word rails.
The last lift can differ from the first by a kernel translation. -/
structure Detour (V : Alphabet E) (f : G →* E) (K : ℕ)
    (p a b c d e l z : G) : Prop where
  mark : W.d a p + W.d p b = W.d a b
  opt : W.d a b = V.d (f a) (f b)
  bc : A.spanGap b c
  cd : W.Remote V f p K c d
  de : A.spanGap d e
  el : W.Remote V f p K e l
  lt : A.spanGap l z
  close : f z = f a

def Shortest (V : Alphabet E) (f : G →* E) (K : ℕ)
    (p : G) (n m : ℕ) :=
  ∀ a b c d e l z, A.Detour V f K p a b c d e l z →
    n ≤ W.d a b + W.d c d + W.d e l ∧
    (W.d a b + W.d c d + W.d e l = n → m ≤ W.d a z)

theorem minimize (h : A.Detour V f K p a b c d e l z) :
    ∃ a b c d e l z, A.Detour V f K p a b c d e l z ∧
      A.Shortest V f K p (W.d a b + W.d c d + W.d e l) (W.d a z) := by
  let costs (n m : ℕ) := ∃ a b c d e l z, A.Detour V f K p a b c d e l z ∧
    W.d a b + W.d c d + W.d e l = n ∧ W.d a z = m
  have u : ∃ n, ∃ m, costs n m := ⟨_,_,_,_,_,_,_,_,_,h,rfl,rfl⟩
  have v : ∃ m, costs (Nat.find u) m := Nat.find_spec u
  obtain ⟨a,b,c,d,e,l,z,s,r,q⟩ := Nat.find_spec v
  refine ⟨_,_,_,_,_,_,_,s,?_⟩
  rw [q,r]
  intro a b c d e l z witness
  exact ⟨Nat.find_min' u ⟨_,_,_,_,_,_,_,_,witness,rfl,rfl⟩,
    fun j => Nat.find_min' v ⟨_,_,_,_,_,_,_,witness,j,rfl⟩⟩


include pr ft hm in
theorem impossible (hh : W.FourPoint δ) (h : A.Detour V f A.shade p a b c d e l a) :
    False := by
  have j : W.Bend p b a 0 := by
    have := h.mark
    unfold Bend
    rw [W.d_symm b p,W.d_symm b a]
    omega
  rcases W.split_bend c hh j with u|u
  · exact h.cd.far (V.from_end _ (A.shadow pr ft hm h.bc u (by omega)).2).1
  rcases W.split_bend d hh u with v|v
  · exact remote_bend pr h.cd v (by unfold shade; omega)
  rcases W.split_bend e hh v with s|s
  · exact h.el.far (V.from_end _ (A.shadow pr ft hm h.de s (by omega)).2).1
  rcases W.split_bend l hh s with r|r
  · exact remote_bend pr h.el r (by unfold shade; omega)
  exact h.el.far (V.from_end _ (A.shadow pr ft hm h.lt r (by omega)).1).2

end
end IU1077.Spin.Marking
