import IU13BCodeAbsolute

namespace IU13B.ModelBT.Wadge.Projective.SyntaxTree
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU16410.ZFCModel.Bank13B2
open Line.Lz
variable {M E : ZFCModel.{0}} {o X U V A B D H R T Y W P J S Z F K L : M.obj}
  {a b c d e f g h i j k l m n r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


theorem node_borel (s : SigmaOn M X B) (c : M.AtMost a M.omega)
    (p : Val M o X a U) (n : ¬M.mem a o)
    (h : ∀ b, M.mem b a → ∀ V, Val M o X b V → M.mem V B) : M.mem U B := by
  obtain ⟨R,r⟩ := M.relate a B (push o (M.env X))
    (fun z => ¬z 0 = z 2 ∧ Val M (z 2) (z 3) (z 0) (z 1))
    (by apply ZFCModel.D.both; · int16410
        apply dVal)
  change M.Rel a B R (fun b V => ¬b = o ∧ Val M o X b V) at r
  obtain ⟨D,d,e⟩ := small_image r c (fun _ _ _ _ _ _ u v => unique u.2 v.2)
  obtain ⟨A,i,j⟩ := Line.Dyad.count_union s d (fun _ l => ((e _).mp l).1)
  obtain ⟨W,w,g⟩ := s.compl _ i
  suffices eq : U = W from eq.symm ▸ w
  apply M.laws.ext
  intro x
  rw [g]
  by_cases hx : M.mem x X
  · rw [node p n hx,and_iff_right hx,j]
    apply not_congr
    constructor
    · rintro ⟨b,V,k,l,y,z⟩
      exact ⟨V,(e _).mpr ⟨h _ k _ y,b,k,l,y⟩,z⟩
    rintro ⟨V,m,z⟩
    obtain ⟨_,b,k,l,y⟩ := (e _).mp m
    exact ⟨b,V,k,l,y,z⟩
  exact iff_of_false (fun m => hx (smaller p _ m)) (fun v => hx v.1)

theorem borel (top : ∀ V, M.mem V T ↔ CantorOpen M V)
    (s : Generated M (M.power M.omega) T B) (t : M.isTrans H) (c : M.AtMost H M.omega)
    (m : M.mem a H) (p : Val M M.omega (M.power M.omega) a U) : M.mem U B := by
  obtain ⟨F,_,e⟩ := table t M.omega (M.power M.omega)
  obtain ⟨D,d⟩ := M.cut H (push F (M.env B))
    (fun z => ∃ V, M.atPair (z 1) (z 0) V ∧ ¬M.mem V (z 2)) (by int16410)
  change ∀ i, M.mem i D ↔ M.mem i H ∧ ∃ V, M.atPair F i V ∧ ¬M.mem V B at d
  by_contra bad
  obtain ⟨i,b,k⟩ := M.laws.foundation D (nonempty_set ((d _).mpr ⟨m,U,(e _ _).mpr ⟨m,p⟩,bad⟩))
  obtain ⟨u,V,w,no⟩ := (d _).mp b
  have v := ((e _ _).mp w).2
  apply no
  by_cases n : M.mem i M.omega
  · refine s.opens V ((top _).mpr ⟨smaller v,?_⟩)
    intro x hx
    exact ⟨_,M.laws.infinity.1.2 _ n,fun y hy f =>
      (leaf v n hy).mpr ((f _ ((M.mem_succ _ _).mpr (.inr rfl))).mp ((leaf v n (smaller v _ hx)).mp hx))⟩
  apply node_borel s.sigma (ZFCModel.trans (sub_bound (t _ u)) c) v n
  intro j l Z z
  by_contra r
  exact k _ l ((d _).mpr ⟨t _ u _ l,Z,(e _ _).mpr ⟨t _ u _ l,z⟩,r⟩)

end IU13B.ModelBT.Wadge.Projective.SyntaxTree
