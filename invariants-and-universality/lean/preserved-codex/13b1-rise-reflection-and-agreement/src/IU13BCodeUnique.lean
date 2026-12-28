import IU13BCodeTotal

namespace IU13B.ModelBT.Wadge.Projective.SyntaxTree
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU16410.ZFCModel.Bank13B2
open Line.Lz
variable {M E : ZFCModel.{0}} {o X U V A B D H R T Y W P J S Z F K L : M.obj}
  {a b c d e f g h i j k l m n r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


theorem unique (p : Val M o X a U) (q : Val M o X a V) : U = V := by
  obtain ⟨T,t,m⟩ := ground_transitive_cover M a
  obtain ⟨F,c,e⟩ := table t o X
  obtain ⟨B,d⟩ := M.cut T (M.env F)
    (fun s => ∃ U V, M.atPair (s 1) (s 0) U ∧ M.atPair (s 1) (s 0) V ∧ ¬U = V)
    (by int16410)
  change ∀ i, M.mem i B ↔ M.mem i T ∧ ∃ U V, M.atPair F i U ∧ M.atPair F i V ∧ ¬U = V at d
  by_contra ne
  have b := (d _).mpr ⟨m,U,V,(e _ _).mpr ⟨m,p⟩,(e _ _).mpr ⟨m,q⟩,ne⟩
  obtain ⟨i,bi,w⟩ := M.laws.foundation B (nonempty_set b)
  obtain ⟨hi,Z,W,u,v,l⟩ := (d _).mp bi
  have sub {Y D} (y : M.atPair F i Y) (r : M.atPair F i D) : M.sub Y D := by
    intro x k
    have h := c _ _ y
    have g := c _ _ r
    by_cases n : M.mem i o
    · exact (g.2.1 n _ (h.1 _ k)).mpr ((h.2.1 n _ (h.1 _ k)).mp k)
    by_contra bad
    obtain ⟨j,A,j₀,j₁,r₁,m₁⟩ := (g.2.2 n).2 x (h.1 _ k) bad
    obtain ⟨D',r₂,m₂⟩ := (h.2.2 n).1 _ j₀ j₁
    exact w j j₀ ((d _).mpr ⟨t i hi _ j₀,A,D',r₁,r₂,fun f => m₂ _ k (f ▸ m₁)⟩)
  exact l (M.laws.ext Z W fun x => ⟨sub u v x,sub v u x⟩)

theorem node (p : Val M o X a U) (n : ¬M.mem a o) (h : M.mem x X) :
    M.mem x U ↔ ¬∃ b V, M.mem b a ∧ ¬b = o ∧ Val M o X b V ∧ M.mem x V := by
  obtain ⟨F,c,r⟩ := p
  have g := (c _ _ r).2.2 n
  constructor
  · rintro m ⟨b,V,j,l,k,t⟩
    obtain ⟨Z,z,q⟩ := g.1 b j l
    exact q x m (unique k ⟨_,c,z⟩ ▸ t)
  intro no
  by_contra w
  obtain ⟨b,V,j,l,k,t⟩ := g.2 _ h w
  exact no ⟨b,V,j,l,⟨F,c,k⟩,t⟩

theorem leaf (p : Val M o X a U) (n : M.mem a o) (h : M.mem x X) :
    M.mem x U ↔ M.mem a x := by
  obtain ⟨F,c,r⟩ := p
  exact (c _ _ r).2.1 n _ h

end IU13B.ModelBT.Wadge.Projective.SyntaxTree
