import IU11122RealGraphs

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

/-- All Baire digits are assigned. For an arbitrary larger set of
raw inputs, even a malformed graph outside the typed product gets zero. -/
theorem total_reader (jr : JointReader V J L X b S c E) (Y : V.obj) :
    ∃ R, V.Map R Y S ∧ ∀ z, V.mem z Y →
      (V.mem z X → V.app R z = V.app E z) ∧
      (¬ V.mem z X → ZeroCut V (V.app R z)) ∧
      ((¬ ∃ y, Normalized V y ∧ Tends V L z y) → ZeroCut V (V.app R z)) := by
  obtain ⟨I,a,hi,_,ha⟩ := make_interval V
  obtain ⟨_,_,g,iso⟩ := signed_maps hi
  obtain ⟨cx,hz,_⟩ := iso.middle ha
  obtain ⟨r,hr⟩ := V.relate Y S (push X (push E (V.env (V.app g a))))
    (fun z => (V.mem (z 0) (z 2) → V.atPair (z 3) (z 0) (z 1)) ∧
      (¬ V.mem (z 0) (z 2) → z 1 = z 4)) (by int16410)
  have me := jr.measurable.1
  obtain ⟨R,mR,sel⟩ := select hr (by
    intro z _
    by_cases m : V.mem z X
    · exact ⟨_,(me.2 _ m).1,fun _ => (me.2 _ m).2,fun h => (h m).elim⟩
    exact ⟨_,(jr.signed _).mpr cx,fun h => (m h).elim,fun _ => rfl⟩)
  refine ⟨R,mR,fun z mz => ?_⟩
  have ok (m : V.mem z X) : V.app R z = V.app E z := (map_at me ((sel _ mz).1 m)).symm
  have bad (h : ¬ V.mem z X) : ZeroCut V (V.app R z) := by
    have eq : V.app R z = V.app g a := (sel _ mz).2 h
    rw [eq]; exact hz
  refine ⟨ok,bad,fun no => ?_⟩
  by_cases m : V.mem z X
  · rw [ok m]; exact jr.fallback _ m no
  exact bad m

theorem divergent_zero (jr : JointReader V J L X b S c E) (lx : Lexicon V J A L)
    (hQ : PositiveCodes V Q) (mz : V.mem z X) (bad : ¬ GapCauchy V L Q z) :
    ZeroCut V (V.app E z) := by
  apply jr.fallback z mz
  rintro ⟨y,cy,conv⟩
  obtain ⟨o,ho,_⟩ := cy.2.2
  exact bad ((gap_test _ _ _ _).mpr (limit_pass lx jr.source.1 mz hQ ho cy conv).1.2.2)

theorem evaluate_signed (jr : JointReader V J L X b S c E) (me : V.Map e V.omega V.omega)
    (md : V.Map d J V.two) (lk : ∀ n, V.mem n V.omega → Lookup V L e d n (V.app W n))
    (cy : Normalized V y) (lim : CutLimit V W y) (ps : Psi V y x) :
    V.mem (V.ordered e d) X ∧ V.app E (V.ordered e d) = x := by
  have mz := (jr.source.1 _).mpr ⟨e,d,rfl,me,md⟩
  exact ⟨mz,psi_unique (jr.reads _ mz _ cy (stream_tends lk cy lim)) ps⟩


variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

def NamedBits (F : (𝓔).obj) :=
  ArrayRead fair P gen F ∧ ∀ i v, V.mem i j → V.mem v V.two →
    ((𝓔).app F (ι i) = ι v ↔ ∃ e ∈ G, BitEvent V.toSets x i v e)

theorem one_array : ∃ F, NamedBits fair P gen F := by
  obtain ⟨F,mF,bit,cyl⟩ := internal_array fair P gen
  exact ⟨F,⟨mF,cyl⟩,bit⟩

theorem named_unique {F H : (𝓔).obj} (hf : NamedBits fair P gen F)
    (hh : NamedBits fair P gen H) : F = H := by
  have eq (a) (ma : (𝓔).mem a (ι j)) : (𝓔).app F a = (𝓔).app H a := by
    obtain ⟨i,mi,rfl⟩ := (old_members P gen _ _).mp ma
    have mv := (hf.1.1.2 _ ma).1
    rw [← check_two P gen] at mv
    obtain ⟨v,hv,e⟩ := (old_members P gen _ _).mp mv
    exact e.symm.trans ((hh.2 i v mi hv).mpr ((hf.2 i v mi hv).mp e.symm)).symm
  have sub : (𝓔).sub (ι j) (ι j) := fun _ h => h
  exact (𝓔).laws.ext F H (fun i => ⟨(graph_sub hf.1.1 hh.1.1 sub).mpr
    (fun a ma => (eq _ ma).symm) i,(graph_sub hh.1.1 hf.1.1 sub).mpr eq i⟩)

end
end IU11122
