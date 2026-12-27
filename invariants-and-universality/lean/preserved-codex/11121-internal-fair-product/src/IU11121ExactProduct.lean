import IU11121CountableLaws
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D E F K M L : N V} {l h o z : V.obj}

open IU11121.Forcing (Intersection intersection cap_event)
variable (P : Data V j x b c f g)

include P

theorem Data.finite_subadditive (ha : V.mem a b) (hd : V.mem d b)
    (un : UnionOf V.toSets a d t) :
    ∃ z, Cut V.toSets z ∧ Add V.toSets (V.app g a) (V.app g d) z ∧ V.sub (V.app g t) z := by
  obtain ⟨u,df⟩ := difference V.laws d a
  have hu := P.diff hd ha df
  have join : UnionOf V.toSets a u t := by intro r; rw [un,df]; tauto
  have dis : Disjoint V.toSets a u := fun r ra ru => ((df r).mp ru).2 ra
  obtain ⟨z,cz,ad⟩ := add_exists (P.cut ha) (P.cut hd)
  exact ⟨z,cz,ad,add_mono (P.cut ha) (P.cut hu) (P.cut (P.cup ha hd un)) (P.cut ha) (P.cut hd)
    cz (P.additive ha hu dis join) ad (fun _ h => h) (P.mono hu hd (fun _ h => ((df _).mp h).1))⟩

omit P

/-- The original extension map, arbitrary internal countable sums,
a common ground factor, and exact normalization on this same carrier. -/
theorem exact_product (V : ZFCModel.{0}) (k : V.obj) :
    ∃ j x b c f g, Construction V k j x b c f g ∧
      Probability V.toSets x b g ∧ FairProduct V.toSets k j x b g ∧
      V.mem V.empty b ∧ V.app g V.empty = V.empty ∧ V.mem x b ∧ UnitOne V.toSets (V.app g x) ∧
      (∀ a d t, V.mem a b → V.mem d b → UnionOf V.toSets a d t →
        ∃ z, Cut V.toSets z ∧ Add V.toSets (V.app g a) (V.app g d) z ∧ V.sub (V.app g t) z) ∧
      ∀ p, V.Map p V.omega b →
        ∃ a s u y h r q, V.mem a b ∧ UnionSeq V.toSets p a ∧ Totals V g p s ∧
          (∀ t, (∀ n, V.mem n V.omega → V.sub (V.app s n) t) → V.sub (V.app g a) t) ∧
          (Apart V p → ∀ z, V.mem z (V.app g a) ↔ ∃ n, V.mem n V.omega ∧ V.mem z (V.app s n)) ∧
          V.sub u j ∧ V.AtMost u V.omega ∧ Algebra V u y h ∧ Meas V.toSets x b y h r ∧
          Restricts V x u r ∧ V.Map q V.omega h ∧
          (∀ n, V.mem n V.omega → Pre V.toSets x r (V.app q n) (V.app p n)) ∧
          ∃ d, V.mem d h ∧ UnionSeq V.toSets q d ∧ Pre V.toSets x r d a := by
  obtain ⟨j,x,b,c,f,g,H⟩ := internal_product V k
  have d : Data V j x b c f g := ⟨H.2.1,H.2.2.2.1,H.2.2.2.2.2.1⟩
  refine ⟨j,x,b,c,f,g,H,d.probability,H.complete,event_empty d.alg,d.empty,d.alg.2.1.2.1,d.full,
    fun _ _ _ => d.finite_subadditive,?_⟩
  intro p mp
  obtain ⟨u,y,h,r,q,v,a,uj,sm,al,me,rr,mq,rq,vh,dq,ab,up,pa⟩ := sequence_readout d.alg mp
  obtain ⟨s,tot,le,eq⟩ := d.series mp up
  exact ⟨a,s,u,y,h,r,q,ab,up,tot,le,eq,uj,sm,al,me,rr,mq,rq,v,vh,dq,pa⟩

end
end IU11121.ProductSpace

