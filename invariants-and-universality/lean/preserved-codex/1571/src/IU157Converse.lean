module
public import IU157Atoms
public import IU157Staircase

/-! The finite converse. The two projections of the product use respectively
(b,c',d), (b',c,d), (b',c',d) and (b',c,d'), (b,c,d), (b,c,d').
Each projection repairs the missing equations on one face. At least one
projection separates each required inequation. -/
@[expose] public section
open FirstOrder FirstOrder.Language
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Olive
namespace Mixer

variable {M B : Type u} {n : ℕ} {L : Language.{u,u}}

def two (x y : Fin n → M) (i : Fin 2 × Fin n) := ![x,y] i.1 i.2
def three (x y z : Fin n → M) (i : Fin 3 × Fin n) := ![x,y,z] i.1 i.2

variable [L.Structure M] [L.Structure (B × B)] (m : Mixer L M B)

theorem two_join (x y z a b c x' y' z' a' b' c' : Fin n → M) :
    two (m.join x y z a b c) (m.join x' y' z' a' b' c') =
      m.join (two x x') (two y y') (two z z') (two a a') (two b b') (two c c') := by
  funext i
  rcases i with ⟨⟨_ | _ | j, hj⟩,k⟩
  · rfl
  · rfl
  · omega

theorem three_join (x y z a b c x' y' z' a' b' c' x'' y'' z'' a'' b'' c'' : Fin n → M) :
    three (m.join x y z a b c) (m.join x' y' z' a' b' c') (m.join x'' y'' z'' a'' b'' c'') =
      m.join (three x x' x'') (three y y' y'') (three z z' z'')
        (three a a' a'') (three b b' b'') (three c c' c'') := by
  funext i
  rcases i with ⟨⟨_ | _ | _ | j, hj⟩,k⟩
  · rfl
  · rfl
  · rfl
  · omega

theorem two_rect (x y z w : Fin n → M) :
    ∀ i, m.R (two x y i) (two x w i) (two z y i) (two z w i) := by
  rintro ⟨⟨_ | _ | j, hj⟩,k⟩
  · exact m.patch.parallel (x k) (z k)
  · exact m.patch.diag (y k) (w k)
  · omega

theorem three_rect (a x y z w : Fin n → M) :
    ∀ i, m.R (three a x y i) (three a x w i) (three a z y i) (three a z w i) := by
  rintro ⟨⟨_ | _ | _ | j, hj⟩,k⟩
  · exact m.patch.parallel (a k) (a k)
  · exact m.patch.parallel (x k) (z k)
  · exact m.patch.diag (y k) (w k)
  · omega

include m in
theorem staircase_forces {p : Tests L n}
    {S : Equations L (Fin 2 × Fin n)} {T : Equations L (Fin 3 × Fin n)}
    (hs : ∀ b, Reads S (p.phi b)) (ht : Reads T p.psi)
    {a b b' c c' d d' x y : Fin n → M}
    (h : Staircase p M (fun _ v w => color S (two v w))
      (fun u v w => color T (three u v w)) a b b' c c' d d' x y) :
    ∃ u v w t, p.pair (B × B) false u v ∧ p.pair (B × B) true v w ∧
      p.pair (B × B) true v t ∧ p.triple (B × B) u w t ∧
      p.pair (B × B) false u w ∧ p.pair (B × B) false u t ∧ p.pair (B × B) false w t := by
  unfold Reads at hs
  obtain ⟨⟨ab,hb⟩,⟨bc,hbc,hbc'⟩,⟨bd,hbd,hbd'⟩,⟨acd,ht₁,ht₂,ht₃,ht₄⟩,⟨ac,hc⟩,⟨ad,hd⟩,
    ⟨cd,h₁,h₂,h₃,h₄⟩⟩ := h
  refine ⟨m.join a a a a a a,m.join b b' b' b' b b,m.join c' c c' c c c,
    m.join d d d d' d d',?_,?_,?_,?_,?_,?_,?_⟩
  · refine (hs false (x := two a b) (y := two (m.join a a a a a a)
      (m.join b b' b' b' b b)) ?_).mp ab
    rw [m.two_join]
    exact m.join_color (.inl ⟨rfl,hb,hb⟩) (.inl ⟨hb,rfl,rfl⟩) (.inl (.inr ⟨rfl,rfl⟩))
  · refine (hs true (x := two b' c) (y := two (m.join b b' b' b' b b)
      (m.join c' c c' c c c)) ?_).mp bc
    rw [m.two_join]
    exact m.join_color (.inl ⟨hbc,rfl,hbc'⟩)
      (.inr (.inr ⟨rfl,rfl,two b c',two b' c,two b' c',hbc,rfl,hbc',m.two_rect b c b' c'⟩))
      (.inr (.inr ⟨rfl,rfl⟩))
  · refine (hs true (x := two b d) (y := two (m.join b b' b' b' b b)
      (m.join d d d d' d d')) ?_).mp bd
    rw [m.two_join]
    exact m.join_color
      (.inr (.inr ⟨rfl,rfl,two b' d',two b d,two b d',hbd,rfl,hbd',m.two_rect b' d b d'⟩))
      (.inl ⟨hbd,rfl,hbd'⟩) (.inl (.inr ⟨rfl,rfl⟩))
  · refine (ht (x := three a c d) (y := three (m.join a a a a a a)
      (m.join c' c c' c c c) (m.join d d d d' d d')) ?_).mp acd
    rw [m.three_join]
    exact m.join_color
      (.inr (.inl ⟨rfl,rfl,three a c' y,three a c d,three a c y,
        ht₂,rfl,ht₁,m.three_rect a c' d c y⟩))
      (.inr (.inl ⟨rfl,rfl,three a c d,three a x d',three a x d,
        rfl,ht₄,ht₃,m.three_rect a c d' x d⟩))
      (.inl (.inl ⟨rfl,rfl⟩))
  · refine (hs false (x := two a c) (y := two (m.join a a a a a a)
      (m.join c' c c' c c c)) ?_).mp ac
    rw [m.two_join]
    exact m.join_color (.inl ⟨hc,rfl,hc⟩) (.inl ⟨rfl,rfl,rfl⟩) (.inl (.inl ⟨rfl,rfl⟩))
  · refine (hs false (x := two a d) (y := two (m.join a a a a a a)
      (m.join d d d d' d d')) ?_).mp ad
    rw [m.two_join]
    exact m.join_color (.inl ⟨rfl,rfl,rfl⟩) (.inl ⟨hd,rfl,hd⟩) (.inr (.inl ⟨rfl,rfl⟩))
  · refine (hs false (x := two c d) (y := two (m.join c' c c' c c c)
      (m.join d d d d' d d')) ?_).mp cd
    rw [m.two_join]
    exact m.join_color
      (.inr (.inl ⟨rfl,rfl,two c' y,two c d,two c y,h₂,rfl,h₁,m.two_rect c' d c y⟩))
      (.inr (.inl ⟨rfl,rfl,two c d,two x d',two x d,rfl,h₄,h₃,m.two_rect c d' x d⟩))
      (.inl (.inl ⟨rfl,rfl⟩))

end Mixer

open Mixer in
theorem no_weak_of_mix {L : Language.{u,u}} [L.IsAlgebraic] {C : Class L}
    (hC : CanMix C) : ¬WeakQF C := by
  classical
  rintro ⟨n,p,hq,hf,hw⟩
  obtain ⟨S₀,h₀⟩ := finite_atoms (hq.1 false)
  obtain ⟨S₁,h₁⟩ := finite_atoms (hq.1 true)
  obtain ⟨T,ht⟩ := finite_atoms hq.2
  let S := S₀ ∪ S₁
  have hs (b) : Reads S (p.phi b) := by
    cases b
    · exact h₀.mono Finset.subset_union_left
    · exact h₁.mono Finset.subset_union_right
  obtain ⟨M,s,hM,a,b,b',c,c',d,d',x,y,h⟩ := Tests.staircase hf
    (fun _ _ _ v w => color S (two v w)) (fun _ _ u v w => color T (three u v w))
  obtain ⟨B,t,hB,⟨m⟩⟩ := hC M hM
  obtain ⟨u,v,w,z,e₁,e₂,e₃,e₄,e₅,e₆,e₇⟩ := m.staircase_forces hs ht h
  exact hw (B × B) hB u v w z e₁ e₂ e₃ e₄ e₅ e₆ e₇

#print axioms no_weak_of_mix
end IU.Root.Ch17.JointGroups.Boundary.Olive
