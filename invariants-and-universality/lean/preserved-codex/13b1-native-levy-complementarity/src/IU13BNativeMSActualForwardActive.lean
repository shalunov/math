import IU13BNativeMSPackedRankValues
import IU13BNativeMSPackedBranchFromRank
import IU13BNativeMSOrdinalFactorRecord

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_active_weak_rank_projects
    {κ θ Ω π l r Key Heights Edge I S C VC Y VY N H VH Z R T : M.obj}
    (ok : M.Ordinal κ) (wk : M.mem M.omega κ)
    (ord : M.Ordinal θ) (θ0 : M.mem M.empty θ) (Ω0 : M.mem M.empty Ω)
    (bound : ¬M.AtMost θ Z) (wf : InternallyWellFounded M Z R)
    (keys : M.Map Key M.omega I) (hm : M.Map H S VH) (ym : M.Map Y S VY) (cm : M.Map C S VC)
    (uRead : ∀ s g, M.mem (M.ordered s g) Z ↔ M.mem s S ∧ M.mem g (M.app C s))
    (rel : M.Rel Z Z R (WeakLabelRankEdge M))
    (legal : ∀ s, M.mem s S → M.mem (M.app C s) (M.app N s))
    (scopeY : ∀ s a, M.mem s S → M.mem a (M.app N s) → M.sub a (M.app Y s))
    (complete : ∀ s, M.mem s S → CompleteOn M κ (M.app N s))
    (powers : ∀ s, M.mem s S →
      NativeOrdinalPowerPack M (M.app Y s) (M.app N s) θ (M.app H s))
    (rankScope : ∀ s D T L, M.mem s S →
      NativeOrdinalPowerRecord M (M.app Y s) (M.app N s) θ D T L → M.sub T Ω)
    (visible : ∀ s, M.mem s I → WeakKeyActive M π l r M.omega s M.empty M.one M.two → M.mem s S)
    (heights : ∀ i s A D T L, M.atPair Key i s → M.mem s S → M.atPair Heights i A →
      M.app H s = M.ordered D (M.ordered T L) → A = T)
    (factors : ∀ i j s t e f D T L D' T' L', M.atPair Key i s → M.atPair Key j t →
      M.mem s S → M.mem t S → e = M.ordered i j → M.atPair Edge e f →
      M.app H s = M.ordered D (M.ordered T L) → M.app H t = M.ordered D' (M.ordered T' L') →
      EarlierWeakCandidate M s t ∧ ∃ p,
        M.Map p (M.app Y t) (M.app Y s) ∧
        (∀ b, M.mem b (M.app Y t) → M.sub (M.app p b) b) ∧
        MeasuresBy M (M.app Y t) (M.app Y s) (M.app N t) (M.app N s) p ∧
        NativeOrdinalFactorRecord M (M.app Y t) T T' L L' p f)
    (tree : WeakPackedCode M π Key Heights Edge Ω T) :
    PackedGameBranch M Ω T l r := by
  obtain ⟨h,hr,rank⟩ := internal_wf_rank_below_uniform_bound ord bound wf
  have csub s (ss : M.mem s S) : M.sub (M.app C s) (M.app Y s) := scopeY _ _ ss (legal _ ss)
  obtain ⟨_,F,fm,fr⟩ := actual_total_legal_rank_array ym cm hr θ0
    (fun s a ss aC => (uRead _ _).mpr ⟨ss,aC⟩)
  have fMap s (ss : M.mem s S) := supportMap_iff.mp (fr _ ss).1
  have fRead s (ss : M.mem s S) a (aC : M.mem a (M.app C s)) :
      M.app (M.app F s) a = M.app h (M.ordered s a) := by
    obtain ⟨g,rfl,e⟩ := ((fr _ ss).2 _ _ (csub _ ss _ aC) ((fMap _ ss).2 _ (csub _ ss _ aC)).2).1 aC
    exact (map_at hr e).symm
  obtain ⟨G,gm,gRead⟩ := actual_legal_ordinal_values hm fm powers fMap rankScope
  have value s (ss : M.mem s S) {D T L}
      (e : M.app H s = M.ordered D (M.ordered T L))
      (rec : NativeOrdinalPowerRecord M (M.app Y s) (M.app N s) θ D T L) :
      M.app G s = M.app L (M.app F s) := by
    have mf := (rec.1 _).mpr (fMap _ ss)
    exact packed_function_rank_is_unique (⟨_,_,_,_,rfl,e,rec⟩) (gRead _ ss)
      ⟨_,_,_,_,rfl,e,(rec.2.2.1.2 _ mf).2⟩
  refine actual_packed_branch_from_visible_stage_rank keys gm Ω0 visible ?_ ?_ tree
  · intro i s A is ss ia
    obtain ⟨D,T,L,_,rfl,e,rec⟩ := powers _ ss
    rw [heights _ _ _ _ _ _ is ss ia e,value _ ss e rec]
    exact (rec.2.2.1.2 _ ((rec.1 _).mpr (fMap _ ss))).1
  · intro i j s t e f is jt ss ts ee ef
    obtain ⟨D,T,L,_,rfl,h₀,rec₀⟩ := powers _ ss
    obtain ⟨D',T',L',_,rfl,h₁,rec₁⟩ := powers _ ts
    obtain ⟨st,p,pMap,pSub,pU,fact⟩ := factors _ _ _ _ _ _ _ _ _ _ _ _ is jt ss ts ee ef h₀ h₁
    let up := (native_ordinal_power_record_exact (fun A h => scopeY _ A ts h)).mp rec₁
    let dn := (native_ordinal_power_record_exact (fun A h => scopeY _ A ss h)).mp rec₀
    have lowF := (dn.maps _).mpr (fMap _ ss)
    have highF := (up.maps _).mpr (fMap _ ts)
    have strict : M.mem (M.app L' (M.app F t)) (M.app f (M.app L (M.app F s))) :=
      actual_legal_rank_descends_in_factor ok wk dn up pMap pU (complete _ ts) (fun A h => scopeY _ A ts h)
        (legal _ ss) (legal _ ts) (csub _ ss) lowF highF (fRead _ ss) (fRead _ ts)
        (fun a ac lc => rank _ _ ((uRead _ _).mpr ⟨ss,lc⟩) ((uRead _ _).mpr ⟨ts,ac⟩)
          ((rel.2 _ _ ((uRead _ _).mpr ⟨ts,ac⟩) ((uRead _ _).mpr ⟨ss,lc⟩)).mpr
            ⟨_,_,_,_,rfl,rfl,st,pSub _ (csub _ ts _ ac)⟩))
        (fun b c hb hc pull => map_at fact.1 (fact.2.1 _ _ _ _
          (dn.rank.2 _ hb).2 (up.rank.2 _ hc).2 pull))
    rw [value _ ss h₀ rec₀,value _ ts h₁ rec₁]
    exact ⟨_,(fact.1.2 _ (dn.rank.2 _ lowF).1).2,strict⟩

end IU13B1.NativeProjection
