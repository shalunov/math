import IU13BNativeRule5QuotientValues

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb

namespace IU13B1.RankClock.Rule5.Factor

variable {V : ZFCModel.{0}} {X Y j D A H : V.obj}

private def mapTotalIn (V : ZFCModel.{0}) (X D A f : V.obj) :=
  ∀ i, V.mem i X → V.mem i D → ∃ y, V.mem y X ∧ V.mem y A ∧ DeriveEdge V X f i y

private def functionalIn (V : ZFCModel.{0}) (X f : V.obj) :=
  ∀ i, V.mem i X → ∀ a, V.mem a X → ∀ b, V.mem b X →
    DeriveEdge V X f i a → DeriveEdge V X f i b → a = b

def MapInRank (V : ZFCModel.{0}) (X D A f : V.obj) :=
  (∀ p, V.mem p X → V.mem p f →
    ∃ i, V.mem i X ∧ V.mem i D ∧ ∃ a, V.mem a X ∧ V.mem a A ∧ DeriveOrdered V X p i a) ∧
  mapTotalIn V X D A f ∧ functionalIn V X f

theorem mapInRank_iff (tx : V.isTrans X) {f : V.obj}
    (dX : V.mem D X) (aX : V.mem A X) (fX : V.mem f X) :
    MapInRank V X D A f ↔ V.Map f D A := by
  constructor
  · rintro ⟨range,total,func⟩
    have r : V.Rel D A f (V.atPair f) := by
      refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
      intro p pf
      have pX := tx _ fX _ pf
      obtain ⟨i,iX,iD,a,ax,aa,eq⟩ := range _ pX pf
      exact ⟨i,a,iD,aa,(derive_ordered_iff tx pX iX ax).mp eq⟩
    refine (r.map (fun i iD => ?_)).1
    have iX := tx _ dX _ iD
    obtain ⟨a,ax,aa,ia⟩ := total _ iX iD
    exact ⟨a,aa,(derive_edge_iff tx fX iX ax).mp ia,
      fun b ba ib => func _ iX _ (tx _ aX _ ba) _ ax
        ((derive_edge_iff tx fX iX (tx _ aX _ ba)).mpr ib) ia⟩
  · intro m
    refine ⟨?_,?_ ,?_⟩
    · intro p pX pf
      obtain ⟨i,iD,rfl⟩ := m.1 _ pf
      have aA := (m.2 _ iD).1
      have iX := tx _ dX _ iD
      have aX := tx _ aX _ aA
      exact ⟨i,iX,iD,_,aX,aA,(derive_ordered_iff tx pX iX aX).mpr rfl⟩
    · intro i iX iD
      have z := m.2 _ iD
      have bX := tx _ aX _ z.1
      exact ⟨_,bX,z.1,(derive_edge_iff tx fX iX bX).mpr z.2⟩
    · intro i iX a aX b bX ha hb
      exact (map_at m ((derive_edge_iff tx fX iX aX).mp ha)).symm.trans
        (map_at m ((derive_edge_iff tx fX iX bX).mp hb))

theorem mapInRank_adm (V : ZFCModel.{0}) :
    Adm V (fun X s => MapInRank V X (s 0) (s 1) (s 3)) := by
  have ord := derive_ordered_adm V 4 5 6 (by decide) (by decide) (by decide)
  have rows := ((Emb.member V 4 3).imp (((Emb.member V 5 0).and
    (((Emb.member V 6 1).and ord).some 6)).some 5)).all 4
  have leg := derive_edge_adm V 3 4 5 (by decide) (by decide) (by decide)
  have total := ((Emb.member V 4 0).imp (((Emb.member V 5 1).and leg).some 5)).all 4
  have a := derive_edge_adm V 3 4 5 (by decide) (by decide) (by decide)
  have b := derive_edge_adm V 3 4 6 (by decide) (by decide) (by decide)
  have single := ((a.imp (b.imp (Emb.equal V 5 6))).all 6 |>.all 5).all 4
  refine (rows.and (total.and single)).congr ?_
  intro Z v
  simp (disch := decide) only [MapInRank,mapTotalIn,functionalIn,Function.update_self,Function.update_of_ne]

private def FullSpaceIn (V : ZFCModel.{0}) (X D A H : V.obj) :=
  ∀ f, V.mem f X → (V.mem f H ↔ MapInRank V X D A f)

private theorem fullSpaceIn_adm (V : ZFCModel.{0}) :
    Adm V (fun X s => FullSpaceIn V X (s 0) (s 1) (s 2)) := by
  refine (((Emb.member V 3 2).iff (mapInRank_adm V)).all 3).congr ?_
  intro Z v
  simp (disch := decide) only [FullSpaceIn,Function.update_self,Function.update_of_ne]

/-- The entire actual interpreted function stock is preserved on arbitrary
typed target graphs that lie in the elementary target region. In particular
internal finite seed supports of any actual model-natural length are handled. -/
theorem elementary_full_function_space (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (dX : V.mem D X) (aX : V.mem A X) (hX : V.mem H X)
    (h : ∀ f, V.mem f H ↔ V.Map f D A) :
    ∀ f, V.mem f Y → (V.mem f (V.app j H) ↔ V.Map f (V.app j D) (V.app j A)) := by
  have ground : FullSpaceIn V X D A H := fun f fX =>
    (h _).trans (mapInRank_iff tx dX aX fX).symm
  have image := (e.transfer3 (fullSpaceIn_adm V) dX aX hX).mp ground
  intro f fY
  exact (image _ fY).trans (mapInRank_iff ty (e.1.2 _ dX).1 (e.1.2 _ aX).1 fY)

end IU13B1.RankClock.Rule5.Factor
