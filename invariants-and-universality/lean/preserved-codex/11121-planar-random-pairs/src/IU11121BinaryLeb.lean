import IU11121IntervalLaw
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

variable (P : Data V V.omega x b c f g) (rank : Ranks V x b g l)
  (unit : OpenUnit V (V.app g x) i)
include P rank unit

theorem rank_pull_full :
    ∃ s, V.mem s b ∧ V.app g s = V.app g x ∧ Pre V.toSets x l i s := by
  obtain ⟨s,hs,e,v⟩ := rank_truncated P rank (P.cut P.alg.2.1.2.1) (fun _ h => h)
  exact ⟨s,hs,e,fun r => (v r).trans (and_congr_right fun hr =>
    ((and_iff_right (rank_cut P rank hr)).symm.trans (unit _).symm))⟩

theorem rank_pull_ray (ht : V.mem t i) (ray : Ray V.toSets i t a) :
    ∃ s, V.mem s b ∧ V.app g s = t ∧ Pre V.toSets x l a s := by
  obtain ⟨ct,_,sub,ne⟩ := (unit _).mp ht
  obtain ⟨s,hs,e,v⟩ := rank_truncated P rank ct sub
  refine ⟨s,hs,e,fun r => (v r).trans (and_congr_right fun hr => ?_)⟩
  rw [ray,unit]
  exact ⟨fun ⟨nz,le,no⟩ => ⟨⟨rank_cut P rank hr,nz,join_sub (V := V) le sub,fun eq =>
    ne (sub_eq (V := V) sub (eq ▸ le))⟩,le,no⟩,fun h => ⟨h.1.2.1,h.2⟩⟩

theorem uniform_distribution :
    ∃ d μ, Leb V.toSets i d μ ∧ Distribution V x b g l i d μ := by
  obtain ⟨d,gen⟩ := ray_algebra V i
  obtain ⟨y,ml⟩ := rank.1
  obtain ⟨u,hu⟩ := V.cut d (push b (push x (V.env l)))
    (fun z => ∃ t, V.mem t (z 1) ∧ Pull V (z 2) (z 3) (z 0) t) (by unfold Pull; sets16410)
  have code (a) : V.mem a u ↔ V.mem a d ∧ Readable V x b l a :=
    (hu _).trans (and_congr_right fun _ => exists_congr fun _ =>
      and_congr_right fun _ => pull_iff (V := V) ml)
  obtain ⟨s,hs,full,pr⟩ := rank_pull_full P rank unit
  have sig := read_sigma P.alg.2.1 gen.1 ml ⟨s,hs,pr⟩ code
  have sub : V.sub d u := by
    apply gen.2.2 _ sig
    rintro a ⟨t,ht,ray⟩
    obtain ⟨v,hv,_,pv⟩ := rank_pull_ray P rank unit ht ray
    exact (code _).mpr ⟨gen.2.1 _ ⟨t,ht,ray⟩,v,hv,pv⟩
  obtain ⟨μ,dis⟩ := distribute P gen.1 ml (fun _ h => ((code _).mp (sub _ h)).2) pr full
  refine ⟨d,μ,⟨⟨⟨_,P.full,unit⟩,gen⟩,dis.1,?_⟩,dis⟩
  intro t a ht ray
  obtain ⟨w,_,pw,eq⟩ := dis.2 _ (gen.2.1 _ ⟨t,ht,ray⟩)
  obtain ⟨v,_,ev,pv⟩ := rank_pull_ray P rank unit ht ray
  rw [eq,pre_eq (V := V) pw pv,ev]

omit P rank unit in
theorem binary_lebesgue (V : ZFCModel.{0}) :
    ∃ x b c f g l i d μ, Data V V.omega x b c f g ∧ Ranks V x b g l ∧
      OpenUnit V (V.app g x) i ∧ Leb V.toSets i d μ ∧ Distribution V x b g l i d μ ∧
      (∀ r, Recurrent V r → V.mem (V.app l r) i) ∧
      (∀ r t, Recurrent V r → Recurrent V t → V.app l r = V.app l t → r = t) := by
  obtain ⟨x,b,c,f,g,P⟩ := Data.for_bits V V.omega
  obtain ⟨l,rank⟩ := P.rank_map
  obtain ⟨i,unit⟩ := unit_interval V (V.app g x)
  obtain ⟨d,μ,law,ds⟩ := uniform_distribution P rank unit
  exact ⟨x,b,c,f,g,l,i,d,μ,P,rank,unit,law,ds,
    fun _ hr => (unit _).mpr (rank_inside P rank hr),fun _ _ => rank_injective P rank⟩

end
end IU11121.ProductSpace
