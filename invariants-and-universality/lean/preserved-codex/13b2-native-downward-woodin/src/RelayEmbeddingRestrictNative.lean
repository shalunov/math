import RelayEmbeddingFunctionSpaceNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {X Y j D A E f : V.obj}

def SeedRestrictIn (V : ZFCModel.{0}) (X E f g : V.obj) :=
  ∀ p, V.mem p X → (V.mem p g ↔ V.mem p f ∧
    ∃ i a, V.mem i X ∧ V.mem a X ∧ V.mem i E ∧ OrderedIn V X p i a)

private theorem seedRestrictIn_adm (V : ZFCModel.{0}) :
    Adm V (fun X s => SeedRestrictIn V X (s 0) (s 1) (s 2)) := by
  have ord := ordered_test V 3 4 5 (by decide) (by decide) (by decide)
  have rhs := (Emb.member V 3 1).and (((Emb.member V 4 0).and ord).some 5 |>.some 4)
  refine ((Emb.member V 3 2).iff rhs |>.all 3).congr ?_
  intro Z s
  simp (disch := decide) only [SeedRestrictIn,Function.update_self,Function.update_of_ne]
  constructor
  · rintro h p pX
    rw [h p pX]
    simp only [and_congr_right_iff]
    intro _
    constructor
    · rintro ⟨i,iX,a,aX,hie,ho⟩
      exact ⟨i,a,iX,aX,hie,ho⟩
    · rintro ⟨i,a,iX,aX,hie,ho⟩
      exact ⟨i,iX,a,aX,hie,ho⟩
  · rintro h p pX
    rw [h p pX]
    simp only [and_congr_right_iff]
    intro _
    constructor
    · rintro ⟨i,a,iX,aX,hie,ho⟩
      exact ⟨i,iX,a,aX,hie,ho⟩
    · rintro ⟨i,iX,a,aX,hie,ho⟩
      exact ⟨i,a,iX,aX,hie,ho⟩

theorem seed_restrict_exists (m : V.Map f D A) (sub : V.sub E D) :
    ∃ g, V.Map g E A ∧ V.sub g f ∧
      ∀ i, V.mem i E → V.app g i = V.app f i := by
  obtain ⟨g,r⟩ := V.relate E A (V.env f) (fun s => V.atPair (s 2) (s 0) (s 1))
    (by sets16410)
  change V.Rel E A g (V.atPair f) at r
  obtain ⟨mg,rg⟩ := r.map (by
    intro i hi
    have hf := m.2 _ (sub _ hi)
    exact ⟨_,hf.1,hf.2,fun _ _ p => (map_at m p).symm⟩)
  have ev : ∀ i, V.mem i E → V.app g i = V.app f i := fun i hi =>
    (map_at m (rg i hi)).symm
  refine ⟨g,mg,?_,ev⟩
  intro p hp
  obtain ⟨i,hi,_,_,rfl⟩ := mg.1 _ hp
  rw [ev i hi]
  exact (m.2 _ (sub _ hi)).2

/-- Restriction to an internal subdomain commutes with the actual rank
embedding. In particular the target evaluation holds also at indices
not in the pointwise image, whenever in the image subdomain. -/
theorem elementary_seed_restrict (e : Elementary V X Y j) (tx : V.isTrans X)
    (ty : V.isTrans Y) (dX : V.mem D X) (aX : V.mem A X) (eX : V.mem E X)
    (fX : V.mem f X) {g : V.obj} (gX : V.mem g X)
    (mf : V.Map f D A) (mg : V.Map g E A) (s : V.sub E D)
    (ev : ∀ i, V.mem i E → V.app g i = V.app f i) :
    ∀ i, V.mem i (V.app j E) → V.app (V.app j g) i = V.app (V.app j f) i := by
  have ground : SeedRestrictIn V X E f g := by
    intro p pX
    constructor
    · intro pg
      obtain ⟨i,hi,_,_,rfl⟩ := mg.1 _ pg
      have iX := tx _ eX _ hi
      have vX := tx _ aX _ (mg.2 _ hi).1
      refine ⟨?_,i,V.app g i,iX,vX,hi,(ordered_in_iff tx pX iX vX).mpr rfl⟩
      rw [ev i hi]
      exact (mf.2 _ (s _ hi)).2
    · rintro ⟨pf,i,a,iX,ax,hi,op⟩
      have pe := (ordered_in_iff tx pX iX ax).mp op
      have rf : V.atPair f i a := by rw [pe] at pf; exact pf
      have ea := map_at mf rf
      rw [pe,← ea,← ev i hi]
      exact (mg.2 _ hi).2
  have img := (e.transfer3 (seedRestrictIn_adm V) eX fX gX).mp ground
  have E_Y := (e.1.2 _ eX).1
  have A_Y := (e.1.2 _ aX).1
  have F_Y := (e.1.2 _ fX).1
  have G_Y := (e.1.2 _ gX).1
  have f_img := (mapInRank_iff ty (e.1.2 _ dX).1 A_Y F_Y).mp
    ((e.transfer3 (mapInRank_adm V) dX aX fX).mp ((mapInRank_iff tx dX aX fX).mpr mf))
  have g_img := (mapInRank_iff ty E_Y A_Y G_Y).mp
    ((e.transfer3 (mapInRank_adm V) eX aX gX).mp ((mapInRank_iff tx eX aX gX).mpr mg))
  intro i hi
  have gp := (g_img.2 _ hi).2
  have gpY := ty _ G_Y _ gp
  obtain ⟨fp,_,_,_,_,_,_⟩ := (img _ gpY).mp gp
  exact (map_at f_img fp).symm

end IU13B2.Dyadic.InternalTree.Loom
