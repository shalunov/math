import IU11122LebesgueLengthNull
import IU11122OpenCoverLower

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}

theorem totals_compare (ht : Totals V η f t) (hs : Totals V g p s)
    (step : ∀ n, V.mem n V.omega → Cut V.toSets (V.app η (V.app f n)) ∧
      Cut V.toSets (V.app g (V.app p n)) ∧
      V.sub (V.app η (V.app f n)) (V.app g (V.app p n))) :
    ∀ n, V.mem n V.omega → V.sub (V.app t n) (V.app s n) := by
  obtain ⟨_,mt⟩ := ht.1
  obtain ⟨_,ms⟩ := hs.1
  let pred := fun n => ∃ u v, V.atPair t n u ∧ V.atPair s n v ∧ V.sub u v
  have read (n) (mn : V.mem n V.omega) : pred n ↔ V.sub (V.app t n) (V.app s n) := by
    constructor
    · rintro ⟨u,v,tu,sv,le⟩
      rw [map_at mt tu,map_at ms sv]
      exact le
    exact fun le => ⟨_,_,(mt.2 _ mn).2,(ms.2 _ mn).2,le⟩
  have ind := V.induct (push t (V.env s)) (fun z =>
    ∃ u v, V.atPair (z 1) (z 0) u ∧ V.atPair (z 2) (z 0) v ∧ V.sub u v) (by int16410)
  have alln : ∀ n, V.mem n V.omega → pred n := by
    apply ind
    · apply (read _ V.laws.infinity.1.1).mpr
      rw [ht.2.1,hs.2.1]
      exact fun _ h => h
    intro n mn ih
    have sn := V.laws.infinity.1.2 _ mn
    obtain ⟨a,b,le⟩ := step n mn
    exact (read _ sn).mpr (add_mono (ht.2.2 _ mn).1 a (ht.2.2 _ sn).1
      (hs.2.2 _ mn).1 b (hs.2.2 _ sn).1 (ht.2.2 _ mn).2 (hs.2.2 _ mn).2
      ((read n mn).mp ih) le)
  exact fun n mn => (read n mn).mp (alln n mn)

theorem measurable_length_enclosure (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (law : SignedRayLaw V S c η) (book : OpenBook V S c J H)
    (len : LengthGraph V J g) (cov : OpenCover V J H c Z p f)
    (tot : Totals V g p s) (bd : PrefixCeiling V s q) :
    ∃ u, V.mem u c ∧ V.sub Z u ∧ ¬ V.mem q (V.app η u) := by
  obtain ⟨u,mu,un,sub⟩ := open_cover_union law.1.1 cov
  have mf := cov.1.2.1
  obtain ⟨t,ht⟩ := probability_totals law.1 mf
  have cmp := totals_compare ht tot (by
    intro n mn
    have le := len.2 _ (cov.1.1.2 _ mn).1
    have me := (mf.2 _ mn).1
    exact ⟨law.1.2.2.1 _ me,open_length_cut le,
      charge_le_length hs law me (list_decoded book cov.1 mn) le⟩)
  refine ⟨u,mu,sub,fun hit => ?_⟩
  have cu : OpenCover V J H c u p f := ⟨cov.1,fun y my => (un y).mp my⟩
  obtain ⟨n,mn,mem⟩ := open_cover_reaches law.1 mu cu ht hit
  obtain ⟨_,ms⟩ := tot.1
  exact bd n _ mn (ms.2 _ mn).2 (cmp n mn q mem)

theorem small_length_enclosures (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η)
    (sub : V.sub Z S) (null : LebesgueLengthNull V Z) (m : N V) (hm : 0 < m) :
    ∃ u, V.mem u c ∧ V.sub Z u ∧ ¬ V.mem (frac 1 m) (V.app η u) := by
  obtain ⟨J,g,cat,len,covers⟩ := null
  obtain ⟨J',H,book⟩ := open_book rc
  have eq : J' = J := V.laws.ext _ _ fun i => (book.1 i).trans (cat i).symm
  subst J'
  obtain ⟨p,s,mp,hit,tot,bd⟩ := covers _ m.num (N.pos.mp hm)
  obtain ⟨f,cov⟩ := interval_hits_cover sub book mp hit
  exact measurable_length_enclosure hs law book len cov ((raw_length_totals len mp).mp tot) bd

end
end IU11122
