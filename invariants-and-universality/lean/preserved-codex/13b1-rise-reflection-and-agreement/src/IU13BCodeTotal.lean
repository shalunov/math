import IU13BCodeSyntax

namespace IU13B.ModelBT.Wadge.Projective.SyntaxTree
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU16410.ZFCModel.Bank13B2
open Line.Lz
variable {M E : ZFCModel.{0}} {o X U V A B D H R T Y W P J S Z F K L : M.obj}
  {a b c d e f g h i j k l m n r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


theorem table (h : M.isTrans T) (o X : M.obj) :
    ∃ F, Cert M o X F ∧ ∀ a U, M.atPair F a U ↔ M.mem a T ∧ Val M o X a U := by
  obtain ⟨F,r⟩ := M.relate T (M.power X) (push o (M.env X))
    (fun s => Val M (s 2) (s 3) (s 0) (s 1)) (by apply dVal)
  change M.Rel T (M.power X) F (Val M o X) at r
  have e (a U) : M.atPair F a U ↔ M.mem a T ∧ Val M o X a U := by
    constructor
    · intro i
      obtain ⟨_,_,b,c,q⟩ := r.1 _ i
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) q
      exact ⟨b,(r.2 _ _ b c).mp i⟩
    rintro ⟨b,k⟩
    exact (r.2 _ _ b ((M.laws.power_spec _ _).mpr (smaller k))).mpr k
  refine ⟨F,?_,e⟩
  intro a U i
  obtain ⟨m,G,p,w⟩ := (e _ _).mp i
  exact (p _ _ w).mono (fun _ l _ k => (e _ _).mpr ⟨h _ m _ l,G,p,k⟩)

theorem total (o X a : M.obj) : ∃ U, Val M o X a U := by
  obtain ⟨T,t,m⟩ := ground_transitive_cover M a
  obtain ⟨F,c,e⟩ := table t o X
  obtain ⟨B,d⟩ := M.cut T (M.env F) (fun s => ¬∃ U, M.atPair (s 1) (s 0) U)
    (by int16410)
  change ∀ i, M.mem i B ↔ M.mem i T ∧ ¬∃ U, M.atPair F i U at d
  by_contra bad
  have b : M.mem a B := (d _).mpr ⟨m,fun ⟨_,p⟩ => bad ⟨_,((e _ _).mp p).2⟩⟩
  obtain ⟨i,bi,w⟩ := M.laws.foundation B (nonempty_set b)
  obtain ⟨hi,n⟩ := (d _).mp bi
  have prev (j) (k : M.mem j i) : ∃ V, M.atPair F j V :=
    Classical.byContradiction fun z => w j k ((d _).mpr ⟨t _ hi _ k,z⟩)
  apply n
  by_cases k : M.mem i o
  · obtain ⟨U,u⟩ := M.cut X (M.env i) (fun s => M.mem (s 1) (s 0)) (by int16410)
    exact ⟨U,(e _ _).mpr ⟨hi,attach c ⟨fun _ h => ((u _).mp h).1,
      fun _ _ h => (u _).trans (and_iff_right h),fun g => (g k).elim⟩⟩⟩
  obtain ⟨U,u⟩ := M.cut X (push i (push o (M.env F)))
    (fun s => ¬∃ j V, M.mem j (s 1) ∧ ¬j = s 2 ∧ M.atPair (s 3) j V ∧ M.mem (s 0) V)
    (by int16410)
  change ∀ x, M.mem x U ↔ M.mem x X ∧ ¬∃ j V, M.mem j i ∧ ¬j = o ∧
    M.atPair F j V ∧ M.mem x V at u
  refine ⟨U,(e _ _).mpr ⟨hi,attach c ⟨fun _ h => ((u _).mp h).1,fun h => (k h).elim,
    fun _ => ⟨?_,fun x l r => Classical.byContradiction fun z => r ((u _).mpr ⟨l,z⟩)⟩⟩⟩⟩
  intro j l r
  obtain ⟨V,v⟩ := prev _ l
  exact ⟨V,v,fun _ q z => ((u _).mp q).2 ⟨_,_,l,r,v,z⟩⟩

end IU13B.ModelBT.Wadge.Projective.SyntaxTree
