import UpperRankTransfer
set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

variable {M : ZFCModel.{0}} {κ H : M.obj} (h : Inaccessible M κ) (v : levels M κ H)
local notation "V" => rankModel h v
local notation "S" => rankSets h v

theorem codes_iff (n X U : (V).obj) :
    codes V n X U ↔ codes M n.val X.val U.val := by
  have tr := v.trans h.1.1 (at_top _ _)
  constructor
  · intro c s
    constructor
    · intro m
      let s' : (S).obj := ⟨s,tr _ U.property _ m⟩
      exact (map_iff h v s' n X).mp ((c s').mp m)
    · intro mp
      let s' : (S).obj := ⟨s,rank_map_mem h v n.property X.property mp⟩
      exact (c s').mpr ((map_iff h v s' n X).mpr mp)
  · intro c s
    exact (c s.val).trans (map_iff h v s n X).symm

theorem column_iff (n X s t i : (V).obj) :
    column V n X s t i ↔ column M n.val X.val s.val t.val i.val := by
  have tr := v.trans h.1.1 (at_top _ _)
  constructor
  · rintro ⟨f,g,eq⟩
    have mf := (map_iff h v s n X).mp f
    have mg := (map_iff h v t n X).mp g
    refine ⟨mf,mg,?_⟩
    intro j jn ji
    let j' : (S).obj := ⟨j,tr _ n.property _ jn⟩
    have ji' : j' ≠ i := fun e => ji (congrArg Subtype.val e)
    exact (map_app_val h v mf j' jn).symm.trans
      ((congrArg Subtype.val (eq j' jn ji')).trans (map_app_val h v mg j' jn))
  · rintro ⟨mf,mg,eq⟩
    refine ⟨(map_iff h v s n X).mpr mf,(map_iff h v t n X).mpr mg,?_⟩
    intro j jn ji
    exact Subtype.ext ((map_app_val h v mf j jn).trans
      ((eq j.val jn (fun ee => ji (Subtype.ext ee))).trans (map_app_val h v mg j jn).symm))

theorem atom_iff {n X U D i j : (V).obj} (c : codes M n.val X.val U.val)
    (inN : (V).mem i n) (jnN : (V).mem j n) (e : Prop) :
    atom V U D i j e ↔ atom M U.val D.val i.val j.val e := by
  have tr := v.trans h.1.1 (at_top _ _)
  have pred (s : (V).obj) (su : (V).mem s U) :
      ((e ∧ (S).app s i = (S).app s j) ∨ (¬ e ∧ (S).mem ((S).app s i) ((S).app s j))) ↔
      ((e ∧ M.app s.val i.val = M.app s.val j.val) ∨
        (¬ e ∧ M.mem (M.app s.val i.val) (M.app s.val j.val))) := by
    have m := (c s.val).mp su
    have l := map_app_val h v (f := s) (a := n) (b := X) m i inN
    have r := map_app_val h v (f := s) (a := n) (b := X) m j jnN
    constructor
    · rintro (⟨ep,g⟩|⟨en,g⟩)
      · exact .inl ⟨ep,l.symm.trans ((congrArg Subtype.val g).trans r)⟩
      · exact .inr ⟨en,by
          change M.mem ((S).app s i).val ((S).app s j).val at g
          rwa [l,r] at g⟩
    · rintro (⟨ep,g⟩|⟨en,g⟩)
      · exact .inl ⟨ep,Subtype.ext (l.trans (g.trans r.symm))⟩
      · right
        refine ⟨en,?_⟩
        change M.mem ((S).app s i).val ((S).app s j).val
        rwa [l,r]
  constructor
  · intro c s
    constructor
    · intro sd
      let s' : (V).obj := ⟨s,tr _ D.property _ sd⟩
      obtain ⟨su,cond⟩ := (c s').mp sd
      exact ⟨su,(pred s' su).mp cond⟩
    · rintro ⟨su,cond⟩
      let s' : (V).obj := ⟨s,tr _ U.property _ su⟩
      exact (c s').mpr ⟨su,(pred s' su).mpr cond⟩
  · intro c s
    exact (c s.val).trans (and_congr_right fun su => (pred s su).symm)

theorem minus_iff (U D Y : (V).obj) :
    minus V U D Y ↔ minus M U.val D.val Y.val := by
  have tr := v.trans h.1.1 (at_top _ _)
  constructor
  · intro c s
    exact ⟨fun sy => (c ⟨s,tr _ Y.property _ sy⟩).mp sy,
      fun ⟨su,nd⟩ => (c ⟨s,tr _ U.property _ su⟩).mpr ⟨su,nd⟩⟩
  · exact fun c s => c s.val

theorem meet_iff (D E Y : (V).obj) :
    meet V D E Y ↔ meet M D.val E.val Y.val := by
  have tr := v.trans h.1.1 (at_top _ _)
  constructor
  · intro c s
    exact ⟨fun sy => (c ⟨s,tr _ Y.property _ sy⟩).mp sy,
      fun ⟨sd,se⟩ => (c ⟨s,tr _ D.property _ sd⟩).mpr ⟨sd,se⟩⟩
  · exact fun c s => c s.val

theorem project_iff (n X D i Y : (V).obj) :
    project V n X D i Y ↔ project M n.val X.val D.val i.val Y.val := by
  have tr := v.trans h.1.1 (at_top _ _)
  constructor
  · intro c s
    constructor
    · intro sy
      let s' : (V).obj := ⟨s,tr _ Y.property _ sy⟩
      obtain ⟨t,td,l⟩ := (c s').mp sy
      exact ⟨t.val,td,(column_iff h v n X s' t i).mp l⟩
    · rintro ⟨t,td,l⟩
      let s' : (V).obj := ⟨s,rank_map_mem h v n.property X.property l.1⟩
      let t' : (V).obj := ⟨t,tr _ D.property _ td⟩
      exact (c s').mpr ⟨t',td,(column_iff h v n X s' t' i).mpr l⟩
  · intro c s
    exact ⟨fun sy => by
      obtain ⟨t,td,l⟩ := (c s.val).mp sy
      let t' : (V).obj := ⟨t,tr _ D.property _ td⟩
      exact ⟨t',td,(column_iff h v n X s t' i).mpr l⟩,
      fun ⟨t,td,l⟩ => (c s.val).mpr ⟨t.val,td,(column_iff h v n X s t i).mp l⟩⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets

