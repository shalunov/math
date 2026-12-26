import CohenOrdinaryFilterTruth16410

/-! Genuine set-sized ordinal stages of ground objects, via internal
collapse codes. No external well-foundedness and no rank axiom. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000

namespace IU16410.CohenRealization
open ZFCModel
variable {V : ZFCModel.{0}}

def CollapseOf (V : ZFCModel.{0}) (D R f T : V.obj) : Prop :=
  V.Map f D T ∧ (∀ x, V.mem x T → ∃ i, V.mem i D ∧ V.atPair f i x) ∧
  V.isTrans T ∧ ∀ i j x y, V.mem i D → V.mem j D → V.atPair f i x →
    V.atPair f j y → (V.atPair R i j ↔ V.mem x y)

def RelationOnDomain (V : ZFCModel.{0}) (D R : V.obj) : Prop :=
  ∀ z, V.mem z R → ∃ i j, V.mem i D ∧ V.mem j D ∧ z = V.ordered i j

private theorem dCollapseOf (V : ZFCModel.{0}) (D R f T : Nat) :
    V.D (fun s => CollapseOf V (s D) (s R) (s f) (s T)) := by
  unfold CollapseOf Sets.isTrans
  sets16410

private theorem dRelationOnDomain (V : ZFCModel.{0}) (D R : Nat) :
    V.D (fun s => RelationOnDomain V (s D) (s R)) := by
  unfold RelationOnDomain
  int16410

/-- If an internal relation has two transitive interpretations,
their roots agree. Ground Foundation is applied only to the internal
set of disagreements in the range of one of the interpretations. -/
theorem collapse_value_unique {D R f T h U i x y : V.obj}
    (cf : CollapseOf V D R f T) (ch : CollapseOf V D R h U)
    (fx : V.atPair f i x) (hy : V.atPair h i y) : x = y := by
  obtain ⟨mf,of,tf,rf⟩ := cf
  obtain ⟨mh,oh,th,rh⟩ := ch
  let bad := fun (z : V.obj) => ∃ j w, V.mem j D ∧ V.atPair f j z ∧ V.atPair h j w ∧ z ≠ w
  have d : V.D (fun s => ∃ j w, V.mem j (s 1) ∧ V.atPair (s 2) j (s 0) ∧
      V.atPair (s 3) j w ∧ s 0 ≠ w) := by
    unfold Ne
    int16410
  obtain ⟨B,code⟩ := V.cut T (push D (push f (V.env h))) _ d
  have read (z) : V.mem z B ↔ V.mem z T ∧ bad z := code z
  by_contra ne
  have xB := (read x).mpr ⟨(pair_domain mf fx).2,i,y,(pair_domain mf fx).1,fx,hy,ne⟩
  obtain ⟨z,zB,min⟩ := V.laws.foundation B (nonempty_set xB)
  obtain ⟨zT,j,w,jD,fz,hw,zw⟩ := (read z).mp zB
  have wU := (pair_domain mh hw).2
  have eqBelow {v u k : V.obj} (vz : V.mem v z) (fv : V.atPair f k v) (hv : V.atPair h k u) :
      v = u := by
    by_contra n
    exact min v vz ((read v).mpr ⟨tf z zT v vz,k,u,(pair_domain mf fv).1,fv,hv,n⟩)
  apply zw
  apply V.laws.ext
  intro u
  constructor
  · intro uz
    obtain ⟨k,kD,fu⟩ := of u (tf _ zT _ uz)
    have hu := (mh.2 k kD).2
    have rel := (rf k j u z kD jD fu fz).mpr uz
    have mem := (rh k j _ w kD jD hu hw).mp rel
    exact (eqBelow uz fu hu).symm ▸ mem
  · intro uw
    obtain ⟨k,kD,hu⟩ := oh u (th _ wU _ uw)
    have fu := (mf.2 k kD).2
    have rel := (rh k j u w kD jD hu hw).mpr uw
    have mem := (rf k j _ z kD jD fu fz).mp rel
    exact eqBelow mem fu hu ▸ mem

private def CodeValue (V : ZFCModel.{0}) (c x : V.obj) : Prop :=
  ∃ D R i f T, c = V.ordered D (V.ordered R i) ∧ V.mem i D ∧
    RelationOnDomain V D R ∧ CollapseOf V D R f T ∧ V.atPair f i x

private theorem dCodeValue (V : ZFCModel.{0}) (c x : Nat) :
    V.D (fun s => CodeValue V (s c) (s x)) := by
  unfold CodeValue
  apply D.some
  apply D.some
  apply D.some
  apply D.some
  apply D.some
  have front : V.D (fun s => s (c+5) = V.ordered (s 4) (V.ordered (s 3) (s 2))) := by
    have inside : V.D (fun s => ∃ v, v = V.ordered (s 3) (s 2) ∧
        s (c+5) = V.ordered (s 4) v) := by
      apply D.some
      exact (D.orderedEq V 0 4 3).both (D.orderedEq V (c+6) 5 0)
    apply inside.congr
    intro s
    exact ⟨fun ⟨_,rfl,e⟩ => e,fun e => ⟨_,rfl,e⟩⟩
  exact front.both ((D.atom V 2 4).both ((dRelationOnDomain V 4 3).both
    ((dCollapseOf V 4 3 1 0).both (D.atPair V 1 2 (x+5)))))

private theorem code_value_unique {c x y : V.obj}
    (h : CodeValue V c x) (k : CodeValue V c y) : x = y := by
  obtain ⟨D,R,i,f,T,e,_,_,hr,fx⟩ := h
  obtain ⟨D',R',i',g,U,e',_,_,hs,gy⟩ := k
  obtain ⟨rfl,pair⟩ := ordered_inj (e.symm.trans e')
  obtain ⟨rfl,rfl⟩ := ordered_inj pair
  exact collapse_value_unique hr hs fx gy

/-- Hereditary *internal* size stage: all actual transitive
collapse values coded on a subset of the given ground ordinal. -/
def StageMember (V : ZFCModel.{0}) (a x : V.obj) : Prop :=
  ∃ D R i f T, V.sub D a ∧ V.mem i D ∧ RelationOnDomain V D R ∧
    CollapseOf V D R f T ∧ V.atPair f i x

def RankStage (V : ZFCModel.{0}) (a B : V.obj) : Prop :=
  ∀ x, V.mem x B ↔ StageMember V a x

private theorem dStageMember (V : ZFCModel.{0}) (a x : Nat) :
    V.D (fun s => StageMember V (s a) (s x)) := by
  unfold StageMember
  apply D.some
  apply D.some
  apply D.some
  apply D.some
  apply D.some
  exact (D.sub V 4 (a+5)).both ((D.atom V 2 4).both ((dRelationOnDomain V 4 3).both
    ((dCollapseOf V 4 3 1 0).both (D.atPair V 1 2 (x+5)))))

theorem dRankStage (V : ZFCModel.{0}) (a B : Nat) :
    V.D (fun s => RankStage V (s a) (s B)) := by
  unfold RankStage
  apply D.every
  exact (D.atom V 0 (B+1)).iff (dStageMember V (a+1) 0)

/-- Every given stage is an actual ground set. The possible codes are
bounded first by ground products and powersets. Only the unique roots
of the valid codes are then collected by ground Replacement. -/
theorem rank_stage_exists (V : ZFCModel.{0}) (a : V.obj) :
    ∃! B, RankStage V a B := by
  obtain ⟨P,hP⟩ := V.cartesian a a
  obtain ⟨Q,hQ⟩ := V.cartesian (V.power P) a
  obtain ⟨C,hC⟩ := V.cartesian (V.power a) Q
  have d : V.D (fun s => ∃ x, CodeValue V (s 0) x) := D.some (dCodeValue V 1 0)
  obtain ⟨K,hK⟩ := V.cut C (V.env C) _ d
  have valid (c) : V.mem c K ↔ V.mem c C ∧ ∃ x, CodeValue V c x := hK c
  obtain ⟨φ,hφ⟩ := dCodeValue V 1 0
  obtain ⟨B,ran⟩ := V.laws.replacement φ (V.env a) K (by
    intro c hc
    obtain ⟨_,x,h⟩ := (valid c).mp hc
    exact ⟨x,(hφ _).mpr h,fun y hy => code_value_unique ((hφ _).mp hy) h⟩)
  have stage : RankStage V a B := by
    intro x
    constructor
    · intro xB
      obtain ⟨c,cK,p⟩ := (ran x).mp xB
      obtain ⟨D,R,i,f,T,eq,hi,rdom,col,fx⟩ := (hφ _).mp p
      obtain ⟨D',q,d',_,e⟩ := (hC _).mp ((valid c).mp cK).1
      obtain ⟨rfl,_⟩ := ordered_inj (eq.symm.trans e)
      exact ⟨D,R,i,f,T,(V.laws.power_spec _ _).mp d',hi,rdom,col,fx⟩
    · rintro ⟨D,R,i,f,T,s,hi,rdom,col,fx⟩
      let c := V.ordered D (V.ordered R i)
      have pp : V.sub R P := by
        intro z hz
        obtain ⟨j,k,hj,hk,e⟩ := rdom z hz
        exact (hP _).mpr ⟨j,k,s j hj,s k hk,e⟩
      have qq : V.mem (V.ordered R i) Q :=
        (hQ _).mpr ⟨R,i,(V.laws.power_spec _ _).mpr pp,s i hi,rfl⟩
      have cc : V.mem c C := (hC _).mpr ⟨D,_,(V.laws.power_spec _ _).mpr s,qq,rfl⟩
      have cv : CodeValue V c x := ⟨D,R,i,f,T,rfl,hi,rdom,col,fx⟩
      exact (ran _).mpr ⟨c,(valid c).mpr ⟨cc,x,cv⟩,(hφ _).mpr cv⟩
  exact ⟨B,stage,fun S hs => V.laws.ext _ _ fun x => (hs x).trans (stage x).symm⟩

/-- The genuine set of stages exhausts the ground objects: a transitive
ground cover is given an ordinal indexing by the ground's own Choice,
not by a choice of external enumeration or an external collapse. -/
theorem stage_member_some_ordinal (cover : TransitiveCover V) (x : V.obj) :
    ∃ a, V.Ordinal a ∧ StageMember V a x := by
  obtain ⟨T,hT,hx⟩ := cover x
  obtain ⟨a,oa,f,ft,fi,fo⟩ := V.laws.choice T
  obtain ⟨g,gt,_,go,_⟩ := inverse ft fi fo
  obtain ⟨R,rh⟩ := V.relate a a (V.env g)
    (fun s => ∃ u v, V.atPair (s 2) (s 0) u ∧ V.atPair (s 2) (s 1) v ∧ V.mem u v)
    (by int16410)
  have rule (i j) (hi : V.mem i a) (hj : V.mem j a) : V.atPair R i j ↔
      ∃ u v, V.atPair g i u ∧ V.atPair g j v ∧ V.mem u v := rh.2 i j hi hj
  obtain ⟨i,hi,eq⟩ := go x hx
  have good : CollapseOf V a R g T := by
    refine ⟨gt,?_,hT,?_⟩
    · intro z hz
      obtain ⟨j,hj,eq⟩ := go z hz
      exact ⟨j,hj,eq ▸ (gt.2 j hj).2⟩
    · intro j k u v hj hk gu gv
      refine (rule j k hj hk).trans ⟨?_,fun h => ⟨u,v,gu,gv,h⟩⟩
      rintro ⟨w,z,gw,gz,h⟩
      have ew := (map_at gt gw).symm.trans (map_at gt gu)
      have ez := (map_at gt gz).symm.trans (map_at gt gv)
      exact ew ▸ ez ▸ h
  exact ⟨a,oa,a,R,i,g,T,(fun _ h => h),hi,rh.1,good,eq ▸ (gt.2 i hi).2⟩

/-- The internal ordinal predicate is definable at arbitrary variable
positions in the same finite ground language. -/
theorem dRankOrdinal (V : ZFCModel.{0}) (i : Nat) :
    V.D (fun s => V.Ordinal (s i)) := by
  unfold Sets.Ordinal Sets.isTrans
  int16410

end IU16410.CohenRealization

#print axioms IU16410.CohenRealization.collapse_value_unique
#print axioms IU16410.CohenRealization.dRankStage
#print axioms IU16410.CohenRealization.rank_stage_exists
#print axioms IU16410.CohenRealization.stage_member_some_ordinal
#print axioms IU16410.CohenRealization.dRankOrdinal
