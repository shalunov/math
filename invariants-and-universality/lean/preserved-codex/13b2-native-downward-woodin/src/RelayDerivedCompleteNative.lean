import RelayDerivedSeedNative
import IU13BEmbChild
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {X Y j D z I S F : V.obj}

def graphIn (V : ZFCModel.{0}) (X f i x : V.obj) :=
  ∃ p, V.mem p X ∧ V.mem p f ∧ OrderedIn V X p i x

theorem graphIn_iff (tx : V.isTrans X) {f i x : V.obj}
    (fX : V.mem f X) (iX : V.mem i X) (xX : V.mem x X) :
    graphIn V X f i x ↔ V.atPair f i x := by
  refine ⟨?_,?_⟩
  · rintro ⟨p,px,pf,e⟩
    have eq := (ordered_in_iff tx px iX xX).mp e
    change V.mem (V.ordered i x) f
    rwa [←eq]
  · intro m
    have p := tx _ fX _ m
    exact ⟨_,p,m,(ordered_in_iff tx p iX xX).mpr rfl⟩

theorem graphIn_adm (V : ZFCModel.{0}) (f i x : Nat)
    (hf : f < 8) (hi : i < 8) (hx : x < 8) :
    Adm V (fun Z v => graphIn V Z (v f) (v i) (v x)) := by
  have o := ordered_test V 8 i x (by decide) (Nat.lt_trans hi (by decide)) (Nat.lt_trans hx (by decide))
  refine (((Emb.member V 8 f).and o).some 8).congr ?_
  intro Z v
  have ef : f ≠ 8 := Nat.ne_of_lt hf
  have ei : i ≠ 8 := Nat.ne_of_lt hi
  have ex : x ≠ 8 := Nat.ne_of_lt hx
  simp only [graphIn, Function.update_self, Function.update_of_ne ef,
    Function.update_of_ne ei,Function.update_of_ne ex]

def functionalIn (V : ZFCModel.{0}) (X f : V.obj) :
    Prop :=
  ∀ i, V.mem i X → ∀ a, V.mem a X → ∀ b, V.mem b X →
    graphIn V X f i a → graphIn V X f i b → a = b

theorem functionalIn_adm (V : ZFCModel.{0}) :
    Adm V (fun Z v => functionalIn V Z (v 0)) := by
  have A := graphIn_adm V 0 1 2 (by decide) (by decide) (by decide)
  have B := graphIn_adm V 0 1 3 (by decide) (by decide) (by decide)
  refine (((A.imp (B.imp (Emb.equal V 2 3))).all 3).all 2 |>.all 1).congr ?_
  intro Z v
  simp (disch := decide) only [functionalIn,Function.update_self,Function.update_of_ne]

private def indexedInterIn (V : ZFCModel.{0}) (X I S C : V.obj) : Prop :=
  ∀ u, V.mem u X → (V.mem u C ↔
    ∀ i, V.mem i X → V.mem i I → ∀ b, V.mem b X →
      graphIn V X S i b → V.mem u b)

private theorem indexedInter_adm (V : ZFCModel.{0}) :
    Adm V (fun Z v => indexedInterIn V Z (v 0) (v 1) (v 2)) := by
  have e := graphIn_adm V 1 4 5 (by decide) (by decide) (by decide)
  have q := ((Emb.member V 4 0).imp ((e.imp (Emb.member V 3 5)).all 5)).all 4
  refine (((Emb.member V 3 2).iff q).all 3).congr ?_
  intro Z v
  simp (disch := decide) only [indexedInterIn,Function.update_self,Function.update_of_ne]

/-- Every nonempty internally indexed family below the critical point is
closed under intersection in the derived measure, keeping the literal
source sequence and the same seed. The condition fixing I and its elements
is what is supplied by the critical-point witness for I<κ. -/
theorem derived_seed_indexed_complete (e : Elementary V X Y j)
    (tx : V.isTrans X) (ty : V.isTrans Y) (P : V.mem (V.power D) X)
    (seed : V.mem z (V.app j D)) (f : SeedSection V j D z F)
    (IX : V.mem I X) (SX : V.mem S X) (m : V.Map S I (V.power D))
    (fixI : V.app j I = I) (fix : ∀ i, V.mem i I → V.app j i = i)
    (full : ∀ i, V.mem i I → V.mem (V.app S i) F) :
    ∃ C, V.mem C F ∧
      ∀ u, V.mem u C ↔ V.mem u D ∧ ∀ i, V.mem i I → V.mem u (V.app S i) := by
  classical
  by_cases non : ∃ i, V.mem i I
  swap
  · exact ⟨D,(f _).mpr ⟨fun _ z => z,seed⟩,fun u =>
      (and_iff_left (fun _ h => (non ⟨_,h⟩).elim)).symm⟩
  obtain ⟨C,c⟩ := V.cut D (push I (V.env S))
    (fun s => ∀ i a, V.mem i (s 1) → V.atPair (s 2) i a → V.mem (s 0) a)
    (by sets16410)
  have hC (u) : V.mem u C ↔ V.mem u D ∧ ∀ i, V.mem i I → V.mem u (V.app S i) :=
    (c _).trans (and_congr_right (fun _ =>
      ⟨fun h i hi => h i _ hi (m.2 _ hi).2,
        fun h i a hi e => (map_at m e) ▸ h i hi⟩))
  have CD : V.sub C D := fun u hu => ((hC _).mp hu).1
  have CX := tx _ P _ ((V.laws.power_spec _ _).mpr CD)
  have DX := tx _ P _ ((V.laws.power_spec _ _).mpr (fun _ h => h))
  have zy := ty _ (e.1.2 _ DX).1 _ seed
  have aca (a) (aa : V.mem a (V.power D)) := tx _ P _ aa
  have inject : functionalIn V X S := by
    intro i ix a ax b bx t s
    exact (map_at m ((graphIn_iff tx SX ix ax).mp t)).symm.trans
      (map_at m ((graphIn_iff tx SX ix bx).mp s))
  have imageFunctional : functionalIn V Y (V.app j S) :=
    (e.transfer3 (functionalIn_adm V) SX SX SX).mp inject
  have groundInter : indexedInterIn V X I S C := by
    intro u ux
    refine ⟨?_,?_⟩
    · intro uc i ix ii a ax t
      have eq := map_at m ((graphIn_iff tx SX ix ax).mp t)
      exact eq ▸ ((hC _).mp uc).2 _ ii
    · intro all
      have q (i) (hi : V.mem i I) : V.mem u (V.app S i) := by
        have ix := tx _ IX _ hi
        have ax := aca _ (m.2 _ hi).1
        exact all _ ix hi _ ax ((graphIn_iff tx SX ix ax).mpr (m.2 _ hi).2)
      obtain ⟨i,hi⟩ := non
      exact (hC _).mpr ⟨(V.laws.power_spec _ _).mp (m.2 _ hi).1 _ (q _ hi),q⟩
  have imageInter : indexedInterIn V Y (V.app j I) (V.app j S) (V.app j C) :=
    (e.transfer3 (indexedInter_adm V) IX SX CX).mp groundInter
  refine ⟨C,(f _).mpr ⟨CD,(imageInter _ zy).mpr ?_⟩,hC⟩
  intro i iy iJ a ay r
  have ii : V.mem i I := fixI ▸ iJ
  have bX := aca _ (m.2 _ ii).1
  have jbY := (e.1.2 _ bX).1
  have p : V.atPair (V.app j S) i (V.app j (V.app S i)) := by
    exact Eq.mp (congrArg (fun t => V.atPair (V.app j S) t (V.app j (V.app S i))) (fix i ii))
      (e.atPair tx ty SX (m.2 _ ii).2)
  have q := (graphIn_iff ty (e.1.2 _ SX).1 iy jbY).mpr p
  have eq := imageFunctional _ iy _ ay _ jbY r q
  exact eq.symm ▸ ((f _).mp (full _ ii)).2

end IU13B2.Dyadic.InternalTree.Loom
