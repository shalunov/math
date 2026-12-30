import RelaySharedCopyReceiversNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

private def SelectedFilterLaws (M : ZFCModel.{0}) (X D F : M.obj) :=
  (∀ B, M.mem B X → M.mem B F → ∀ z, M.mem z X → M.mem z B → M.mem z D) ∧
  (∀ B, M.mem B X → ∀ C, M.mem C X → M.mem B F →
    (∀ z, M.mem z X → M.mem z B → M.mem z C) →
    (∀ z, M.mem z X → M.mem z C → M.mem z D) → M.mem C F) ∧
  (∀ B, M.mem B X → ∀ C, M.mem C X → ∀ A, M.mem A X → M.mem B F → M.mem C F →
    (∀ z, M.mem z X → (M.mem z A ↔ M.mem z B ∧ M.mem z C)) → M.mem A F) ∧
  (∀ B, M.mem B X → ∀ C, M.mem C X →
    (∀ z, M.mem z X → M.mem z B → M.mem z D) →
    (∀ z, M.mem z X → (M.mem z C ↔ M.mem z D ∧ ¬ M.mem z B)) →
    (M.mem C F ↔ ¬ M.mem B F))

private theorem selected_filter_laws_adm (M : ZFCModel.{0}) :
    Adm M (fun X q => SelectedFilterLaws M X (q 0) (q 1)) := by
  have bd := ((Emb.member M 5 2).imp (Emb.member M 5 0)).all 5
  have bc := ((Emb.member M 5 2).imp (Emb.member M 5 3)).all 5
  have cd := ((Emb.member M 5 3).imp (Emb.member M 5 0)).all 5
  have inter := ((Emb.member M 5 4).iff ((Emb.member M 5 2).and (Emb.member M 5 3))).all 5
  have diff := ((Emb.member M 5 3).iff ((Emb.member M 5 0).and (Emb.member M 5 2).neg)).all 5
  have bound := ((Emb.member M 2 1).imp bd).all 2
  have up := ((Emb.member M 2 1).imp (bc.imp (cd.imp (Emb.member M 3 1)))).all 3 |>.all 2
  have both := ((Emb.member M 2 1).imp ((Emb.member M 3 1).imp
    (inter.imp (Emb.member M 4 1)))).all 4 |>.all 3 |>.all 2
  have comp := (bd.imp (diff.imp ((Emb.member M 3 1).iff (Emb.member M 2 1).neg))).all 3 |>.all 2
  refine (bound.and (up.and (both.and comp))).congr ?_
  intro X q
  simp (disch := decide) only [SelectedFilterLaws,Function.update_self,Function.update_of_ne]

private theorem selected_filter_source {X D F : M.obj}
    (tx : M.isTrans X) (dx : M.mem D X)
    (typed : ∀ B, M.mem B F → M.sub B D)
    (uf : SeedUltra M D F) : SelectedFilterLaws M X D F := by
  refine ⟨fun _ _ bf z _ => typed _ bf z,?_,?_,?_⟩
  · intro B bx C cx bf bc cd
    exact uf.up _ _ bf (fun z zb => bc _ (tx _ bx _ zb) zb)
      (fun z zc => cd _ (tx _ cx _ zc) zc)
  · intro B bx C _ A ax bf cf inter
    refine uf.meet _ _ _ bf cf ?_
    intro z
    exact ⟨fun za => (inter _ (tx _ ax _ za)).mp za,
      fun h => (inter _ (tx _ bx _ h.1)).mpr h⟩
  · intro B bx C cx bd diff
    refine uf.complement _ _ (fun _ zb => bd _ (tx _ bx _ zb) zb) ?_
    intro z
    exact ⟨fun zc => (diff _ (tx _ cx _ zc)).mp zc,
      fun h => (diff _ (tx _ dx _ h.1)).mpr h⟩

/-- Only subsets of the copied seed domain need to belong to the target.
The source does not need to contain the power set of D. -/
theorem actual_selected_ultra_subsets_image {X Y a D F : M.obj}
    (issuer : Elementary M X Y a) (tx : M.isTrans X) (ty : M.isTrans Y)
    (dx : M.mem D X) (fx : M.mem F X)
    (typed : ∀ B, M.mem B F → M.sub B D)
    (uf : SeedUltra M D F)
    (inside : ∀ B, M.sub B (M.app a D) → M.mem B Y) :
    SeedUltra M (M.app a D) (M.app a F) ∧
      ∀ B, M.mem B (M.app a F) → M.sub B (M.app a D) := by
  have src := selected_filter_source tx dx typed uf
  have dst : SelectedFilterLaws M Y (M.app a D) (M.app a F) :=
    (issuer.transfer3 (selected_filter_laws_adm M) dx fx fx).mp src
  have fy := (issuer.1.2 _ fx).1
  have whole := (issuer.mem_iff dx fx).mpr uf.whole
  have bound B (bf : M.mem B (M.app a F)) : M.sub B (M.app a D) := by
    have by' := ty _ fy _ bf
    exact fun _ zb => dst.1 _ by' bf _ (ty _ by' _ zb) zb
  have comp B C (bd : M.sub B (M.app a D))
      (diff : ∀ z, M.mem z C ↔ M.mem z (M.app a D) ∧ ¬ M.mem z B) :
      M.mem C (M.app a F) ↔ ¬ M.mem B (M.app a F) :=
    dst.2.2.2 _ (inside _ bd) _ (inside _ (fun _ zc => ((diff _).mp zc).1))
      (fun z _ => bd z) (fun z _ => diff z)
  have proper : ¬ M.mem M.empty (M.app a F) := by
    have q := comp (M.app a D) M.empty (fun _ h => h)
      (fun z => iff_of_false (M.laws.empty_spec z) (fun h => h.2 h.1))
    exact fun h => (q.mp h) whole
  refine ⟨⟨⟨whole,proper,?_,?_⟩,comp⟩,bound⟩
  · intro B C bf bc cd
    exact dst.2.1 _ (ty _ fy _ bf) _ (inside _ cd) bf (fun z _ => bc z) (fun z _ => cd z)
  · intro B C A bf cf inter
    have ad : M.sub A (M.app a D) := fun _ za => bound _ bf _ ((inter _).mp za).1
    exact dst.2.2.1 _ (ty _ fy _ bf) _ (ty _ fy _ cf) _ (inside _ ad)
      bf cf (fun z _ => inter z)

private def SelectedCompleteIn (M : ZFCModel.{0}) (X W F D : M.obj) :=
  ∀ S, M.mem S X → MapInRank M X W F S → FamilyHasCommonPoint M X W D S

private theorem selected_complete_adm (M : ZFCModel.{0}) :
    Adm M (fun X q => SelectedCompleteIn M X (q 0) (q 1) (q 2)) := by
  have g := graphIn_adm_wide M 16 3 5 6 (by decide) (by decide) (by decide)
  have fam := ((Emb.member M 4 2).and
    (((Emb.member M 5 0).imp ((g.and (Emb.member M 4 6)).some 6)).all 5)).some 4
  refine (((mapInRank_adm M).imp fam).all 3).congr ?_
  intro X q
  simp (disch := decide) only [SelectedCompleteIn,FamilyHasCommonPoint,
    Function.update_self,Function.update_of_ne]

/-- The common-point property transfers to every sequence belonging
to the target, with no pointwise fixation assumption on the naturals. -/
theorem actual_selected_omega_intersection_image {X Y a D F : M.obj}
    (issuer : Elementary M X Y a) (tx : M.isTrans X) (ty : M.isTrans Y)
    (dx : M.mem D X) (fx : M.mem F X) (wx : M.mem M.omega X)
    (fixW : M.app a M.omega = M.omega)
    (cc : SeedOmegaIntersection M D F)
    (inside : ∀ S, M.Map S M.omega (M.app a F) → M.mem S Y) :
    SeedOmegaIntersection M (M.app a D) (M.app a F) := by
  have src : SelectedCompleteIn M X M.omega F D := by
    intro S sx rel
    have sm := (mapInRank_iff tx wx fx sx).mp rel
    obtain ⟨i,id',read⟩ := cc _ sm
    refine ⟨i,tx _ dx _ id',id',?_⟩
    intro n nx nw
    have ax := tx _ fx _ (sm.2 _ nw).1
    exact ⟨_,ax,(graphIn_iff tx sx nx ax).mpr (sm.2 _ nw).2,read _ nw⟩
  have dst : SelectedCompleteIn M Y (M.app a M.omega) (M.app a F) (M.app a D) :=
    (issuer.transfer3 (selected_complete_adm M) wx fx dx).mp src
  have wy := (issuer.1.2 _ wx).1
  rw [fixW] at dst wy
  intro S sm
  have sy := inside _ sm
  have rel := (mapInRank_iff ty wy (issuer.1.2 _ fx).1 sy).mpr sm
  obtain ⟨i,_,id',read⟩ := dst _ sy rel
  refine ⟨i,id',?_⟩
  intro n nw
  have ny := ty _ wy _ nw
  obtain ⟨A,ay,na,ia⟩ := read _ ny nw
  rw [map_at sm ((graphIn_iff ty sy ny ay).mp na)]
  exact ia

/-- The rank target contains every relevant subset and every actual
internal sequence into the copied measure. -/
theorem actual_selected_ultra_image {X η H a D F : M.obj}
    (h : Inaccessible M η) (r : levels M η H)
    (issuer : Elementary M X (M.app H η) a) (tx : M.isTrans X)
    (dx : M.mem D X) (fx : M.mem F X) (wx : M.mem M.omega X)
    (fixW : M.app a M.omega = M.omega)
    (typed : ∀ B, M.mem B F → M.sub B D)
    (uf : SeedUltra M D F) (cc : SeedOmegaIntersection M D F) :
    SeedUltra M (M.app a D) (M.app a F) ∧
    SeedOmegaIntersection M (M.app a D) (M.app a F) := by
  have ty := r.trans h.1.1 (at_top _ _)
  have dy := (issuer.1.2 _ dx).1
  have fy := (issuer.1.2 _ fx).1
  exact ⟨(actual_selected_ultra_subsets_image issuer tx ty dx fx typed uf
      (fun _ bd => rank_subset_mem r dy bd)).1,
    actual_selected_omega_intersection_image issuer tx ty dx fx wx fixW cc
      (fun _ sm => rank_map_mem h r (rank_omega_mem h r) fy sm)⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
