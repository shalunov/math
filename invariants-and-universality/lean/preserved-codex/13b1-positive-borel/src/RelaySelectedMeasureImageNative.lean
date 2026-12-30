import RelaySharedCopyReceiversNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- A positive set has a preimage which is an actual member of the
second measure. The formula quantifies over the issuer's own objects. -/
private def SelectedPullIn (M : ZFCModel.{0}) (X U V F F' P : M.obj) :=
  ∀ B, M.mem B X → (∀ z, M.mem z X → M.mem z B → M.mem z U) →
    (M.mem B F ↔ ∃ C, M.mem C X ∧ M.mem C F' ∧ RelativeTupleTest M X V P B C)

private theorem selected_pull_adm (M : ZFCModel.{0}) :
    Adm M (fun X q => SelectedPullIn M X (q 0) (q 1) (q 2) (q 3) (q 4)) := by
  have g := graphIn_adm_wide M 16 4 7 8 (by decide) (by decide) (by decide)
  have test := ((Emb.member M 7 6).iff
    ((Emb.member M 7 1).and ((g.and (Emb.member M 8 5)).some 8))).all 7
  have sub := ((Emb.member M 7 5).imp (Emb.member M 7 0)).all 7
  have accepted := ((Emb.member M 6 3).and test).some 6
  refine ((sub.imp ((Emb.member M 5 2).iff accepted)).all 5).congr ?_
  intro X q
  simp (disch := decide) only [SelectedPullIn,RelativeTupleTest,
    Function.update_self,Function.update_of_ne]

private theorem selected_preimage_iff {X U V P B C : M.obj}
    (tx : M.isTrans X) (vx : M.mem V X) (px : M.mem P X)
    (bx : M.mem B X) (cx : M.mem C X) (pm : M.Map P V U) :
    RelativeTupleTest M X V P B C ↔ SeedTest M V C (fun x => M.mem (M.app P x) B) := by
  rw [relative_tuple_test_iff tx vx px bx cx]
  unfold SeedTest
  refine forall_congr' fun x => iff_congr Iff.rfl (and_congr_right fun xv => ?_)
  constructor
  · rintro ⟨y,xy,yb⟩
    rw [map_at pm xy]
    exact yb
  · exact fun h => ⟨_,(pm.2 _ xv).2,h⟩

/-- Transfer the pullback on every B in Y. C may be any ambient
preimage. Extensionality identifies it with the transferred witness. -/
theorem actual_selected_measure_inside {X Y a U V F F' P : M.obj}
    (issuer : Elementary M X Y a) (tx : M.isTrans X) (ty : M.isTrans Y)
    (ux : M.mem U X) (vx : M.mem V X) (fx : M.mem F X) (fx' : M.mem F' X)
    (px : M.mem P X) (pm : M.Map P V U)
    (old : SeedPullMeasure M U V F F' P) :
    ∀ B C, M.mem B Y → M.sub B (M.app a U) →
      SeedTest M (M.app a V) C (fun x => M.mem (M.app (M.app a P) x) B) →
      (M.mem B (M.app a F) ↔ M.mem C (M.app a F')) := by
  have src : SelectedPullIn M X U V F F' P := by
    intro B bx small
    have sub : M.sub B U := fun _ xb => small _ (tx _ bx _ xb) xb
    constructor
    · intro bf
      obtain ⟨C,test⟩ := seed_member_test (a := B) pm
      have cf := (old _ _ sub test).mp bf
      have cx := tx _ fx' _ cf
      exact ⟨C,cx,cf,(selected_preimage_iff tx vx px bx cx pm).mpr test⟩
    · rintro ⟨C,cx,cf,test⟩
      exact (old _ _ sub ((selected_preimage_iff tx vx px bx cx pm).mp test)).mpr cf
  let args := push U (push V (push F (push F' (M.env P))))
  have inside : ∀ i, i < 5 → M.mem (args i) X := by
    intro i hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact ux
    · exact vx
    · exact fx
    · exact fx'
    · exact px
  have dst : SelectedPullIn M Y (M.app a U) (M.app a V)
      (M.app a F) (M.app a F') (M.app a P) :=
    (elementary_transfer_parameters issuer (selected_pull_adm M) 5 args px inside).mp src
  have pm' := elementary_literal_map_image issuer tx ty vx ux px pm
  have vy := (issuer.1.2 _ vx).1
  have py := (issuer.1.2 _ px).1
  intro B C by' sub test
  have move := dst _ by' (fun x _ xb => sub x xb)
  constructor
  · intro bf
    obtain ⟨D,dy,df,relative⟩ := move.mp bf
    have actual := (selected_preimage_iff ty vy py by' dy pm').mp relative
    have dc := M.laws.ext D C (fun x => (actual x).trans (test x).symm)
    exact dc ▸ df
  · intro cf
    have cy := ty _ (issuer.1.2 _ fx').1 _ cf
    exact move.mpr ⟨C,cy,cf,(selected_preimage_iff ty vy py by' cy pm').mpr test⟩

/-- Closure under subsets of the lower copied domain suffices. No
closure of Y under subsets of the upper domain is required. -/
theorem actual_selected_measure_image {X Y a p U V F F' P : M.obj}
    (issuer : Elementary M X Y a) (tx : M.isTrans X) (ty : M.isTrans Y)
    (ux : M.mem U X) (vx : M.mem V X) (fx : M.mem F X) (fx' : M.mem F' X)
    (px : M.mem P X) (pm : M.Map P V U)
    (subY : ∀ B, M.sub B (M.app a U) → M.mem B Y)
    (u : M.app p U = M.app a U) (v : M.app p V = M.app a V)
    (proj : M.app p P = M.app a P) (old : SeedPullMeasure M U V F F' P) :
    SeedPullMeasure M (M.app p U) (M.app p V) (M.app a F) (M.app a F') (M.app p P) := by
  rw [u,v,proj]
  intro B C sub test
  exact actual_selected_measure_inside issuer tx ty ux vx fx fx' px pm old B C
    (subY B sub) sub test

/-- At a rank level, closure under subsets follows directly from the
level definition. -/
theorem actual_selected_measure_rank_image {X η H a p U V F F' P : M.obj}
    (h : Inaccessible M η) (r : levels M η H)
    (issuer : Elementary M X (M.app H η) a) (tx : M.isTrans X)
    (ux : M.mem U X) (vx : M.mem V X) (fx : M.mem F X) (fx' : M.mem F' X)
    (px : M.mem P X) (pm : M.Map P V U)
    (u : M.app p U = M.app a U) (v : M.app p V = M.app a V)
    (proj : M.app p P = M.app a P) (old : SeedPullMeasure M U V F F' P) :
    SeedPullMeasure M (M.app p U) (M.app p V) (M.app a F) (M.app a F') (M.app p P) :=
  actual_selected_measure_image issuer tx (r.trans h.1.1 (at_top _ _)) ux vx fx fx' px pm
    (fun _ sb => rank_subset_mem r (issuer.1.2 _ ux).1 sb) u v proj old

/-- For two actual copied ultrafilters, even closure under subsets of
the lower domain can be dropped. A positive B belongs to Y by
transitivity. For a negative B, apply the positive case to its complement. -/
theorem actual_selected_measure_ultra_image {X Y a p U V F F' P : M.obj}
    (issuer : Elementary M X Y a) (tx : M.isTrans X) (ty : M.isTrans Y)
    (ux : M.mem U X) (vx : M.mem V X) (fx : M.mem F X) (fx' : M.mem F' X)
    (px : M.mem P X) (pm : M.Map P V U)
    (uf : SeedUltra M (M.app a U) (M.app a F))
    (uf' : SeedUltra M (M.app a V) (M.app a F'))
    (u : M.app p U = M.app a U) (v : M.app p V = M.app a V)
    (proj : M.app p P = M.app a P) (old : SeedPullMeasure M U V F F' P) :
    SeedPullMeasure M (M.app p U) (M.app p V) (M.app a F) (M.app a F') (M.app p P) := by
  rw [u,v,proj]
  have move := actual_selected_measure_inside issuer tx ty ux vx fx fx' px pm old
  have pm' := elementary_literal_map_image issuer tx ty vx ux px pm
  have fy := (issuer.1.2 _ fx).1
  intro B C sub test
  constructor
  · intro bf
    exact (move B C (ty _ fy _ bf) sub test).mp bf
  · intro cf
    apply Classical.byContradiction
    intro neg
    obtain ⟨D,d⟩ := M.cut (M.app a U) (M.env B)
      (fun q => ¬ M.mem (q 0) (q 1)) (by sets16410)
    change ∀ x, M.mem x D ↔ M.mem x (M.app a U) ∧ ¬ M.mem x B at d
    have df := (uf.complement _ _ sub d).mpr neg
    obtain ⟨T,t⟩ := seed_member_test (a := D) pm'
    have tf := (move D T (ty _ fy _ df) (fun _ xd => ((d _).mp xd).1) t).mp df
    have cv : M.sub C (M.app a V) := fun _ xc => ((test _).mp xc).1
    have comp : ∀ x, M.mem x T ↔ M.mem x (M.app a V) ∧ ¬ M.mem x C := by
      intro x
      refine (t _).trans (and_congr_right fun xv => ?_)
      exact ((d _).trans (and_iff_right (pm'.2 _ xv).1)).trans
        (not_congr ((test _).trans (and_iff_right xv)).symm)
    exact (uf'.complement _ _ cv comp).mp tf cf

end IU13B2.Dyadic.InternalTree.Loom.RankSets
