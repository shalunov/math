module
public import IU157Negative
public import IU157Profiles
public import IU157Fill
public import IU157Local

/-! Arbitrary first-order tests. The two pair profiles are kept separately,
so the two formulas may have different numbers of existential variables. -/
@[expose] public section
open FirstOrder FirstOrder.Language
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Olive
variable {L : Language.{u,u}} {T S : L.Theory}

theorem presentation_exists [L.IsAlgebraic] (h : SemanticModelCompanion T S)
    {α : Type} [Finite α] (φ : L.Formula α) : Nonempty (Presentation S φ) := by
  obtain ⟨k,q,hq,spec⟩ := uniform_cover h φ
  obtain ⟨E,r⟩ := finite_atoms hq
  exact ⟨k,q,hq,spec,E,r⟩

namespace Mixer
variable {M B : Type u} {n : ℕ} {p : Tests L n}
    [L.Structure M] [L.Structure (B × B)] (m : Mixer L M B)

private theorem two_map {N : IUModel S} (e : (B × B) ↪[L] N)
    (x y : Fin n → B × B) : two (e ∘ x) (e ∘ y) = e ∘ two x y := by
  funext i
  rcases i with ⟨⟨_ | _ | j, hj⟩,k⟩
  · rfl
  · rfl
  · omega

private theorem three_map {N : IUModel S} (e : (B × B) ↪[L] N)
    (x y z : Fin n → B × B) : three (e ∘ x) (e ∘ y) (e ∘ z) = e ∘ three x y z := by
  funext i
  rcases i with ⟨⟨_ | _ | _ | j, hj⟩,k⟩
  · rfl
  · rfl
  · rfl
  · omega

/-- The same four output blocks serve all seven formulas. Witnesses are
chosen separately for each formula by lift_test. The order of the samples
follows the seven rows in Mixer.staircase_forces of §15.7.1. -/
theorem staircase_companion (hM : M ⊨ S) [Nonempty M] {N : IUModel S}
    (e : (B × B) ↪[L] N) (fill : ∀ y z t : M, ∃ v, m.R v y z t)
    (D : ∀ b, Presentation S (p.phi b)) (A : Presentation S p.psi)
    {a b b' c c' d d' x y : Fin n → M}
    (h : Staircase p M
      (fun _ v w => (profile (D false).atoms (two v w),profile (D true).atoms (two v w)))
      (fun u v w => profile A.atoms (three u v w)) a b b' c c' d d' x y) :
    ∃ u v w t, p.pair N false u v ∧ p.pair N true v w ∧
      p.pair N true v t ∧ p.triple N u w t ∧
      p.pair N false u w ∧ p.pair N false u t ∧ p.pair N false w t := by
  obtain ⟨⟨ab,hb⟩,⟨bc,hbc,hbc'⟩,⟨bd,hbd,hbd'⟩,⟨acd,ht₁,ht₂,ht₃,ht₄⟩,⟨ac,hc⟩,⟨ad,hd⟩,
    ⟨cd,h₁,h₂,h₃,h₄⟩⟩ := h
  have ab' := congrArg Prod.fst hb
  have bc₁ := congrArg Prod.snd hbc
  have bc₂ := congrArg Prod.snd hbc'
  have bd₁ := congrArg Prod.snd hbd
  have bd₂ := congrArg Prod.snd hbd'
  have ac' := congrArg Prod.fst hc
  have ad' := congrArg Prod.fst hd
  have cd₁ := congrArg Prod.fst h₁
  have cd₂ := congrArg Prod.fst h₂
  have cd₃ := congrArg Prod.fst h₃
  have cd₄ := congrArg Prod.fst h₄
  refine ⟨e ∘ m.join a a a a a a,e ∘ m.join b b' b' b' b b,e ∘ m.join c' c c' c c c,
    e ∘ m.join d d d d' d d',?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    first
    | unfold Tests.pair
      change Formula.Realize _ (two _ _)
      rw [two_map, m.two_join]
    | unfold Tests.triple
      change Formula.Realize _ (three _ _ _)
      rw [three_map, m.three_join]
  · exact lift_test (D false) hM e fill (p := two a b)
      (.inl ⟨rfl,ab',ab'⟩) (.inl ⟨ab',rfl,rfl⟩) (.inl (.inr ⟨rfl,rfl⟩)) ab
  · exact lift_test (D true) hM e fill (p := two b' c)
      (.inl ⟨bc₁,rfl,bc₂⟩)
      (.inr (.inr ⟨rfl,rfl,two b c',two b' c,two b' c',bc₁,rfl,bc₂,m.two_rect b c b' c'⟩))
      (.inr (.inr ⟨rfl,rfl⟩)) bc
  · exact lift_test (D true) hM e fill (p := two b d)
      (.inr (.inr ⟨rfl,rfl,two b' d',two b d,two b d',bd₁,rfl,bd₂,m.two_rect b' d b d'⟩))
      (.inl ⟨bd₁,rfl,bd₂⟩) (.inl (.inr ⟨rfl,rfl⟩)) bd
  · exact lift_test A hM e fill (p := three a c d)
      (.inr (.inl ⟨rfl,rfl,three a c' y,three a c d,three a c y,
        ht₂,rfl,ht₁,m.three_rect a c' d c y⟩))
      (.inr (.inl ⟨rfl,rfl,three a c d,three a x d',three a x d,
        rfl,ht₄,ht₃,m.three_rect a c d' x d⟩))
      (.inl (.inl ⟨rfl,rfl⟩)) acd
  · exact lift_test (D false) hM e fill (p := two a c)
      (.inl ⟨ac',rfl,ac'⟩) (.inl ⟨rfl,rfl,rfl⟩) (.inl (.inl ⟨rfl,rfl⟩)) ac
  · exact lift_test (D false) hM e fill (p := two a d)
      (.inl ⟨rfl,rfl,rfl⟩) (.inl ⟨ad',rfl,ad'⟩) (.inr (.inl ⟨rfl,rfl⟩)) ad
  · exact lift_test (D false) hM e fill (p := two c d)
      (.inr (.inl ⟨rfl,rfl,two c' y,two c d,two c y,cd₂,rfl,cd₁,m.two_rect c' d c y⟩))
      (.inr (.inl ⟨rfl,rfl,two c d,two x d',two x d,rfl,cd₄,cd₃,m.two_rect c d' x d⟩))
      (.inl (.inl ⟨rfl,rfl⟩)) cd

end Mixer

open Mixer in
theorem companion_no_weak [L.IsAlgebraic] [T.IsUniversal] (h : SemanticModelCompanion T S)
    (hc : CanFill (classOf T)) : ¬ WeakFO (classOf S) := by
  classical
  rintro ⟨n,p,hf,hw⟩
  let D (b : Bool) := (presentation_exists h (p.phi b)).some
  let A := (presentation_exists h p.psi).some
  obtain ⟨M,s,⟨hM,hne⟩,a,b,b',c,c',d,d',x,y,hs⟩ := Tests.staircase hf
    (fun _ _ _ v w => (profile (D false).atoms (two v w),profile (D true).atoms (two v w)))
    (fun _ _ u v w => profile A.atoms (three u v w))
  let _ := s
  obtain ⟨B,t,⟨hB,hneB⟩,m,fill⟩ := hc M ⟨h.models hM.bundled,hne⟩
  let _ := t
  obtain ⟨N,⟨e⟩⟩ := h.extend hB.bundled
  obtain ⟨u,v,w,z,e₁,e₂,e₃,e₄,e₅,e₆,e₇⟩ := m.staircase_companion hM e fill D A hs
  exact hw N ⟨N.is_model,N.nonempty'⟩ u v w z e₁ e₂ e₃ e₄ e₅ e₆ e₇

#print axioms Mixer.staircase_companion
#print axioms companion_no_weak
end IU.Root.Ch17.JointGroups.Boundary.Olive
