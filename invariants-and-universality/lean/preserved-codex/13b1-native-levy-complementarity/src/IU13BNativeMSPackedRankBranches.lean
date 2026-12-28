import IU13BNativeMSPackedRankTree

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

private theorem bits_any (M : ZFCModel.{0}) (a n : M.obj) : ∃ p, BitsAt M a n p := by
  obtain ⟨p,h⟩ := M.cut n (M.env a) (fun q => M.mem (q 0) (q 1)) (by sets16410)
  change ∀ b, M.mem b p ↔ M.mem b n ∧ M.mem b a at h
  exact ⟨p,fun b pb => ((h b).mp pb).1,fun b bn => (h b).trans (and_iff_right bn)⟩

private theorem bits_empty (M : ZFCModel.{0}) (n : M.obj) : BitsAt M M.empty n M.empty :=
  ⟨fun _ e => (M.laws.empty_spec _ e).elim,fun _ _ => Iff.rfl⟩

private theorem bits_unique_same {a n p q : M.obj} (x : BitsAt M a n p) (y : BitsAt M a n q) : p = q :=
  M.laws.ext _ _ (fun _ => ⟨fun h => (y.2 _ (x.1 _ h)).mpr ((x.2 _ (x.1 _ h)).mp h),
    fun h => (x.2 _ (y.1 _ h)).mpr ((y.2 _ (y.1 _ h)).mp h)⟩)

theorem weak_packed_tracks {π F O J θ T : M.obj} (p : WeakPackedCode M π F O J θ T) :
    PackedTracks M θ T := by
  intro x xt
  obtain ⟨n,l,r,g,e,nw,ln,rn,gm,_⟩ := (p _).mp xt
  exact ⟨⟨n,l,r,M.empty,M.empty,M.empty,g⟩,e,nw,ln,rn,(bits_empty _ _).1,
    (bits_empty _ _).1,(bits_empty _ _).1,gm⟩

theorem weak_packed_closed_under_cuts {π F O J θ T : M.obj} (h : WeakPackedCode M π F O J θ T) :
    PackedClosedUnderCuts M T := by
  intro p hp n nw sub
  obtain ⟨m,l,r,g,e,mw,ln,rn,gm,check⟩ := (h _).mp hp
  have ep : p = (⟨m,l,r,M.empty,M.empty,M.empty,g⟩ : PackedTrack M) := PackedTrack.code_inj e
  subst p
  obtain ⟨l₀,lb⟩ := bits_any M l n
  obtain ⟨r₀,rb⟩ := bits_any M r n
  obtain ⟨g₀,g₀m,gsub⟩ := restrict_map gm sub
  let q : PackedTrack M := ⟨n,l₀,r₀,M.empty,M.empty,M.empty,g₀⟩
  have L : same M n l l₀ := fun i iw => (lb.2 _ iw).symm
  have R : same M n r r₀ := fun i iw => (rb.2 _ iw).symm
  refine ⟨q,rfl,(h _).mpr ⟨_,_,_,_,rfl,nw,lb.1,rb.1,g₀m,
    weak_packed_rank_checks_restrict L R sub gsub check⟩,lb,rb,
    bits_empty _ _,bits_empty _ _,bits_empty _ _,gsub⟩

def CompleteWeakPackedRanks (M : ZFCModel.{0}) (π F O J θ l r : M.obj) :=
  ∃ f, M.Map f M.omega θ ∧ ∀ n l₀ r₀ g, M.mem n M.omega →
    BitsAt M l n l₀ → BitsAt M r n r₀ → M.Map g n θ → M.sub g f →
    WeakPackedRanks M π F O J n l₀ r₀ g M.empty M.one M.two

theorem weak_packed_rank_branch_iff {π F O J θ T l r : M.obj}
    (h : WeakPackedCode M π F O J θ T) :
    PackedGameBranch M θ T l r ↔ CompleteWeakPackedRanks M π F O J θ l r := by
  constructor
  · rintro ⟨z,a,x,f,zr,ar,xr,fm,b⟩
    refine ⟨f,fm,fun n l₀ r₀ g nw lb rb gm gf => ?_⟩
    obtain ⟨l',r',z',a',x',g',lb',rb',zb',ab',xb',gf',track⟩ := b _ nw
    obtain ⟨m,L,R,G,e,mw,hl,hr,mm,hcond⟩ := (h _).mp track
    have code : (⟨n,l',r',z',a',x',g'⟩ : PackedTrack M) =
      (⟨m,L,R,M.empty,M.empty,M.empty,G⟩ : PackedTrack M) := PackedTrack.code_inj e
    have eqN := congrArg PackedTrack.n code
    have eqL := congrArg PackedTrack.l code
    have eqR := congrArg PackedTrack.r code
    have eqG := congrArg PackedTrack.g code
    change n = m at eqN
    change l' = L at eqL
    change r' = R at eqR
    change g' = G at eqG
    subst m; subst L; subst R; subst G
    have ge : g = g' := model_word_eq_of_eval gm mm (fun i iw =>
      (map_at fm (gf _ (gm.2 _ iw).2)).symm.trans (map_at fm (gf' _ (mm.2 _ iw).2)))
    rw [bits_unique_same lb lb',bits_unique_same rb rb',ge]
    exact hcond
  · rintro ⟨f,fm,g⟩
    have er : real M M.empty := (M.laws.power_spec _ _).mpr (bits_empty _ M.omega).1
    refine ⟨M.empty,M.empty,M.empty,f,er,er,er,fm,fun n nw => ?_⟩
    obtain ⟨l₀,lb⟩ := bits_any M l n
    obtain ⟨r₀,rb⟩ := bits_any M r n
    obtain ⟨a,am,af⟩ := restrict_map fm (M.omega_ord.1 _ nw)
    exact ⟨l₀,r₀,_,_,_,a,lb,rb,bits_empty _ _,bits_empty _ _,bits_empty _ _,af,
      (h _).mpr ⟨_,_,_,_,rfl,nw,lb.1,rb.1,am,g _ _ _ _ nw lb rb am af⟩⟩

end IU13B1.NativeProjection
