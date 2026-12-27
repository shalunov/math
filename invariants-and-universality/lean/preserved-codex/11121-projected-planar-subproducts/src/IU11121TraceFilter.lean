import IU11121WindowCore
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
open IU11121.Extension IU11121.Forcing IU16410.CohenRealization
variable {b' c' f' g' : V.obj}
variable (H : Data V j x b c f g) (K' : Data V i y b' c' f' g') (L' : Lens V j x i y h p)
variable {G : Set V.obj} (gen : Generic (randomOrder V.laws H.probability) G)
variable (B' : Presentation (randomOrder V.laws K'.probability))
include H K' L' gen

theorem trace_weaker (ha : a ∈ Trace V b' x p G)
    (le : Refines (randomOrder V.laws K'.probability) a d) :
    d ∈ Trace V b' x p G := by
  have md := le.2.1.1
  obtain ⟨ma,t,pre,ht⟩ := ha
  obtain ⟨w,dw,zw⟩ := (show Stronger V.toSets g' a d from le.2.2)
  obtain ⟨u,mu,pu⟩ := (L'.meas H K').2 d md
  have mw := K'.diff ma md dw
  obtain ⟨v,_,pv⟩ := (L'.meas H K').2 w mw
  refine ⟨md,u,pu,lift_event V.laws H.probability gen ht mu
    ⟨v,?_,(L'.law H K' mw pv).2.trans zw⟩⟩
  intro z
  rw [pv,dw,pre,pu]
  tauto

theorem trace_directed (ha : a ∈ Trace V b' x p G) (hd : d ∈ Trace V b' x p G) :
    ∃ r ∈ Trace V b' x p G, Refines (randomOrder V.laws K'.probability) r a ∧
      Refines (randomOrder V.laws K'.probability) r d := by
  have pos := fun {u} => trace_positive H K' L' (a := u) gen
  have pa := pos ha
  have pd := pos hd
  obtain ⟨ma,u,pu,hu⟩ := ha
  obtain ⟨md,v,pv,hv⟩ := hd
  obtain ⟨r,hr⟩ := intersection V.laws a d
  obtain ⟨w,hw⟩ := intersection V.laws u v
  have m : r ∈ Trace V b' x p G := by
    refine ⟨K'.cap ma md hr,w,?_,(filter_cap V.laws H.probability gen
      (gen.valid _ hu).1 (gen.valid _ hv).1 hw).mpr ⟨hu,hv⟩⟩
    intro z
    rw [hw,pu,pv,hr]
    tauto
  exact ⟨r,m,⟨pos m,pa,agrees_sub V.laws K'.probability (fun z h => ((hr z).mp h).1)⟩,
    pos m,pd,agrees_sub V.laws K'.probability (fun z h => ((hr z).mp h).2)⟩

theorem trace_dense (dense : ∀ q, Positive V.toSets b' g' q →
    ∃ a, V.mem a D ∧ Refines (randomOrder V.laws K'.probability) a q)
    (bound : ∀ a, V.mem a D → V.mem a b') :
    ∃ a ∈ Trace V b' x p G, V.mem a D := by
  obtain ⟨E,ee⟩ := V.cut b (push D (V.env p))
    (fun s => ∃ a, V.mem a (s 1) ∧
      ∀ z, V.mem z (s 0) → ∃ w, V.atPair (s 2) z w ∧ V.mem w a) (by int16410)
  obtain ⟨t,gt,mt⟩ := gen.meets (d := E) (by
    intro r hr
    obtain ⟨q,pq,red⟩ := reduction_condition H K' L' hr
    obtain ⟨a,hda,le⟩ := dense q pq
    obtain ⟨u,pu,wu⟩ := red a le
    exact ⟨u,(ee _).mpr ⟨pu.1,a,hda,fun z h => ((wu _).mp h).2⟩,pu,hr,
      agrees_sub V.laws H.probability (fun z h => ((wu z).mp h).1)⟩)
  obtain ⟨mb,a,hda,prop⟩ := (ee _).mp mt
  have ma := bound _ hda
  obtain ⟨u,mu,pre⟩ := (L'.meas H K').2 a ma
  refine ⟨a,⟨ma,u,pre,lift_event V.laws H.probability gen gt mu
    (agrees_sub V.laws H.probability ?_)⟩,hda⟩
  intro z m
  obtain ⟨w,eq,hw⟩ := prop z m
  exact (pre _).mpr ⟨(V.laws.power_spec x _).mp (H.alg.2.1.1 _ mb) _ m,
    (map_at L'.mp eq).symm ▸ hw⟩

include B' in
theorem trace_ground (A : V.obj) :
    ∃ a ∈ Trace V b' x p G, DecidesAt (randomOrder V.laws K'.probability)
      (fun z => V.mem z A) a := by
  obtain ⟨D,dd⟩ := V.cut B'.carrier (push B'.edges (V.env A))
    (fun s => V.mem (s 0) (s 2) ∨ ∀ q, V.atPair (s 1) q (s 0) → ¬ V.mem q (s 2))
    (by int16410)
  obtain ⟨a,ga,ma⟩ := trace_dense H K' L' gen (D := D) (by
    intro q pq
    by_cases ex : ∃ d, Refines (randomOrder V.laws K'.probability) d q ∧ V.mem d A
    · obtain ⟨d,le,m⟩ := ex
      exact ⟨d,(dd d).mpr ⟨(B'.valid d).mpr le.1,.inl m⟩,le⟩
    exact ⟨q,(dd q).mpr ⟨(B'.valid q).mpr pq,.inr fun d h m =>
      ex ⟨d,(B'.edge _ _).mp h,m⟩⟩,self (P := randomOrder V.laws K'.probability) pq⟩)
    (fun d m => ((B'.valid _).mp ((dd _).mp m).1).1)
  exact ⟨a,ga,(((dd a).mp ma).2.imp_right fun h d le => h d ((B'.edge _ _).mpr le))⟩

end
end IU11121.Spectra
