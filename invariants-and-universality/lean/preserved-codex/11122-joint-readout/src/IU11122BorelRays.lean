import IU11122Cauchy

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

/-- General generator argument specialized from IU11121Preimages.basic_meas. -/
theorem measurable_generated {P : V.obj → Prop} (alg : Generated V.toSets y b P) (sig : Sigma V.toSets x c) (m : V.Map f x y)
    (tests : ∀ a, P a → ∃ s, V.mem s c ∧ Pre V.toSets x f a s) :
    Meas V.toSets x c y b f := by
  obtain ⟨B,hB⟩ := V.cut b (push c (push x (V.env f)))
    (fun z => ∃ t, V.mem t (z 1) ∧ Pull V (z 2) (z 3) (z 0) t)
    (by exact D.some ((D.atom V 0 2).both (dPull V 3 4 1 0)))
  have read (a) : V.mem a B ↔ V.mem a b ∧ ∃ s, V.mem s c ∧ Pre V.toSets x f a s :=
    (hB a).trans (and_congr_right fun _ => exists_congr fun _ =>
      and_congr_right fun _ => pull_iff (V := V) m)
  have closed : Sigma V.toSets y B := by
    refine ⟨fun a h => alg.1.1 a ((read _).mp h).1,
      (read _).mpr ⟨alg.1.2.1,x,sig.2.1,fun z => ⟨fun h => ⟨h,(m.2 _ h).1⟩,And.left⟩⟩,?_,?_⟩
    · intro a d e ha hd diff
      obtain ⟨ma,s,ms,ps⟩ := (read _).mp ha
      obtain ⟨md,t,mt,pt⟩ := (read _).mp hd
      obtain ⟨u,hu⟩ := difference V.laws s t
      refine (read _).mpr ⟨alg.1.2.2.1 _ _ _ ma md diff,u,sig.2.2.1 _ _ _ ms mt hu,?_⟩
      intro z
      rw [hu,ps,pt,diff]
      exact ⟨fun h => ⟨h.1.1,h.1.2,fun t => h.2 ⟨h.1.1,t⟩⟩,
        fun h => ⟨⟨h.1,h.2.1⟩,fun t => h.2.2 t.2⟩⟩
    · intro g a mg u
      have mb : V.Map g V.omega b := ⟨mg.1,fun i hi =>
        ⟨((read _).mp (mg.2 i hi).1).1,(mg.2 i hi).2⟩⟩
      obtain ⟨l,ml,sel⟩ := gather (V := V) (c := c) m mg
        (fun i hi => ((read _).mp (mg.2 i hi).1).2)
      obtain ⟨t,mt,ut⟩ := union_event (V := V) sig ml
      refine (read _).mpr ⟨alg.1.2.2.2 _ _ mb u,t,mt,?_⟩
      intro z
      rw [ut,u]
      constructor
      · rintro ⟨i,hi,v⟩
        obtain ⟨zx,q⟩ := (sel _ hi z).mp v
        exact ⟨zx,i,hi,q⟩
      · rintro ⟨zx,i,hi,v⟩
        exact ⟨i,hi,(sel _ hi z).mpr ⟨zx,v⟩⟩
  have sub := alg.2.2 B closed (fun a h => (read _).mpr ⟨alg.2.1 a h, tests a h⟩)
  exact ⟨m,fun a h => ((read _).mp (sub a h)).2⟩


def SignedRay (V : ZFCModel.{0}) (S a : V.obj) :=
  ∃ q, ∀ x, V.mem x a ↔ V.mem x S ∧ V.mem q x

theorem signed_borel (V : ZFCModel.{0}) (S : V.obj) :
    ∃ c, Generated V.toSets S c (SignedRay V S) := by
  refine generate_class (V := V) (P := fun t => SignedRay V (t 0)) ?_
    (V.env S) (fun _ ⟨_,h⟩ x m => ((h x).mp m).1)
  intro idx i
  unfold SignedRay
  int16410

theorem meas_signed (sig : Sigma V.toSets X b) (cod : Generated V.toSets S c (SignedRay V S))
    (ms : ∀ x, V.mem x S ↔ SignedCut V x) (mf : V.Map f X S)
    (obs : ∀ q, SignedQ V q → Observed V X b (fun z => V.mem q (V.app f z))) :
    Meas V.toSets X b S c f := by
  refine measurable_generated cod sig mf ?_
  rintro a ⟨q,ha⟩
  have h : Observed V X b (fun z => V.mem q (V.app f z)) := by
    by_cases sq : SignedQ V q
    · exact obs q sq
    refine obs_congr (obs_const sig False) ?_
    intro z mz
    exact iff_of_false id (fun m => sq ((((ms _).mp (mf.2 _ mz).1).2.2.1 q m).1))
  obtain ⟨s,m,eq⟩ := h
  refine ⟨s,m,fun z => ?_⟩
  constructor
  · intro hz
    have mz := (V.laws.power_spec _ _).mp (sig.1 s m) z hz
    exact ⟨mz,(ha _).mpr ⟨(mf.2 _ mz).1,(eq z mz).mp hz⟩⟩
  exact fun ⟨mz,mem⟩ => (eq z mz).mpr ((ha _).mp mem).2

end
end IU11122
