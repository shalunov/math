import IU11121RowsIntervalAgreement
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def Conditioned (V : ZFCModel.{0}) (S c μ r ν : V.obj) :=
  Probability V.toSets S c ν ∧ ∀ a t, V.mem a c → Intersection V.toSets a r t →
    IU11122.CutDivision V (V.app μ r) (V.app μ t) (V.app ν a) ∧
      (V.app ν a = V.empty ↔ V.app μ t = V.empty)

theorem condition_probability (p : Probability V.toSets S c μ) (mr : V.mem r c)
    (pos : V.app μ r ≠ V.empty) : ∃ ν, Conditioned V S c μ r ν := by
  obtain ⟨h,mh,cap⟩ := IU11122.event_intersections p.1 mr
  obtain ⟨T,cuts⟩ := all_cuts V
  obtain ⟨_,mm⟩ := p.2.1
  obtain ⟨g,mg,read⟩ := IU11122.compose_internal mh mm
  have cm := p.2.2.1 _ mr
  have cg (a) (ma : V.mem a c) : Cut V.toSets (V.app g a) := by
    rw [read _ ma]
    exact p.2.2.1 _ (mh.2 _ ma).1
  obtain ⟨R,hR⟩ := V.relate c T (push g (V.env (V.app μ r))) (fun s =>
    ∃ x, V.atPair (s 2) (s 0) x ∧ IU11122.CutDivision V (s 3) x (s 1))
    (by apply D.some; apply D.both (D.atPair V 6 1 0);exact IU11122.dCutDivision V 7 0 2)
  obtain ⟨ν,mν,ev⟩ := select hR (by
    intro a ma
    obtain ⟨v,dv⟩ := IU11122.division_set (V := V) (V.app μ r) (V.app g a)
    have sub : V.sub (V.app g a) (V.app μ r) := by
      rw [read _ ma]
      exact IU11122.measure_mono p (mh.2 _ ma).1 mr (fun z m => ((cap _ ma _).mp m).2)
    exact ⟨_,(cuts _).mpr (IU11122.division_cut (cg _ ma) sub dv),_,(mg.2 _ ma).2,dv⟩)
  have div (a) (ma : V.mem a c) : IU11122.CutDivision V (V.app μ r) (V.app g a) (V.app ν a) := by
    obtain ⟨x,hx,d⟩ := ev _ ma
    rw [map_at mg (show V.atPair g a x from hx)]
    exact d
  have zero (a) (ma : V.mem a c) := IU11122.division_empty_iff cm (cg _ ma) (div _ ma)
  have cn (a) (ma : V.mem a c) := (cuts _).mp (mν.2 _ ma).1
  refine ⟨ν,⟨p.1,⟨_,mν⟩,cn,?_,?_,?_,?_⟩,?_⟩
  · have me := sigma_empty p.1
    have eq := empty_bound (V := V) (show V.sub (V.app h V.empty) V.empty from
      fun z m => ((cap _ me z).mp m).1)
    exact (zero _ me).mpr (by rw [read _ me,eq,p.2.2.2.1])
  · have ms := p.1.2.1
    have eq : V.app h S = r := V.laws.ext _ _ fun z =>
      (cap _ ms z).trans ⟨And.right,fun m => ⟨event_subset p.1 mr _ m,m⟩⟩
    have full := div _ ms
    rw [read _ ms,eq] at full
    exact IU11122.division_unit cm pos full
  · intro a b t ma mb dis un
    have mt := sigma_cup p.1 ma mb un
    apply IU11122.division_add cm (cg _ ma) (cg _ mb) (cg _ mt) (cn _ ma) (cn _ mb)
      (div _ ma) (div _ mb) (div _ mt)
    rw [read _ ma,read _ mb,read _ mt]
    apply p.2.2.2.2.2.1 _ _ _ (mh.2 _ ma).1 (mh.2 _ mb).1
    · exact fun z m n => dis z ((cap _ ma _).mp m).1 ((cap _ mb _).mp n).1
    intro z
    rw [cap _ ma,cap _ mb,cap _ mt,un]
    tauto
  · intro f a mf inc un
    have ma := p.1.2.2.2 _ _ mf un
    apply IU11122.division_continuous (g := g) (f := f) (h := ν) (div _ ma)
      (fun n mn => div _ (mf.2 _ mn).1)
    obtain ⟨w,mw,hw⟩ := IU11122.compose_internal mf mh
    have iw : Inc V.toSets w := by
      intro n mn z m
      have ms := V.laws.infinity.1.2 _ mn
      rw [hw _ mn,cap _ (mf.2 _ mn).1] at m
      rw [hw _ ms,cap _ (mf.2 _ ms).1]
      exact ⟨inc _ mn _ m.1,m.2⟩
    have uw : UnionSeq V.toSets w (V.app h a) := by
      intro z
      rw [cap _ ma,un]
      have atn (n) (mn : V.mem n V.omega) :
          V.mem z (V.app w n) ↔ V.mem z (V.app f n) ∧ V.mem z r := by
        rw [hw _ mn,cap _ (mf.2 _ mn).1]
      exact ⟨fun ⟨⟨n,mn,hit⟩,m⟩ => ⟨_,mn,(atn _ mn).mpr ⟨hit,m⟩⟩,
        fun ⟨n,mn,m⟩ => ⟨⟨_,mn,((atn _ mn).mp m).1⟩,((atn _ mn).mp m).2⟩⟩
    intro q
    rw [read _ ma,p.2.2.2.2.2.2 _ _ mw iw uw]
    exact exists_congr fun n => and_congr_right fun mn => by rw [hw _ mn,read _ (mf.2 _ mn).1]
  intro a t ma at'
  have eq : t = V.app h a := V.laws.ext _ _ fun z => (at' z).trans (cap _ ma z).symm
  rw [eq,← read _ ma]
  exact ⟨div _ ma,zero _ ma⟩

end
end IU11121.Spectra.FreshRows
