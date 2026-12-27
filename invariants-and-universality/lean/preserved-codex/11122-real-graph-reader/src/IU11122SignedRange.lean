import IU11122NamedRealCode

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

/-- Strict upper ray, witnessed by a smaller excluded signed rational. -/
def SignedAbove (V : ZFCModel.{0}) (x t : V.obj) :=
  SignedQ V t ∧ ∃ u, SignedQ V u ∧ ¬ V.mem u x ∧ SignedLT V u t

/-- Every basic open neighbourhood meets the image. We allow an
unbounded upper endpoint as well as an ordinary open rational interval. -/
def SignedAdherent (V : ZFCModel.{0}) (U E x : V.obj) :=
  ∀ s, V.mem s x →
    (∃ b, V.mem b U ∧ V.mem s (V.app E b)) ∧
    ∀ t, SignedAbove V x t → ∃ b, V.mem b U ∧ V.mem s (V.app E b) ∧ SignedAbove V (V.app E b) t

theorem signed_range_closed (ch : SignedChart V d S E) (cu : PrefixClosed V U)
    (mx : V.mem x S) :
    SignedAdherent V U E x ↔ ∃ b, V.mem b U ∧ V.app E b = x := by
  constructor
  · intro meets
    obtain ⟨me,I,F,g,h,ca,iso,e⟩ := ch
    have cx := (iso.signed _).mp mx
    have ph := iso.normalize x mx
    have cy := phi_normalized cx ph
    suffices close : ClosePrefix V U F (V.app g x) V.empty V.empty by
      obtain ⟨a,ma,ea⟩ := (chart_closed ca cu cy).mp close
      exact ⟨a,ma,(image_equiv ca iso e (cu.1 _ ma) mx).mpr ea⟩
    rintro p q mp ⟨pq,r,pr,nr,lt⟩
    obtain ⟨s,br⟩ := inverse_ratio (normal_mem cy mp)
    have ms := (phi_test cx ph br).mp mp
    have eq (a) (ma : V.mem a U) {t z} (bt : Bridge V t z) :
        V.mem t (V.app E a) ↔ V.mem z (V.app F a) := by
      have m := cu.1 _ ma
      rw [e _ m]
      exact psi_test (chart_normal ca ((V.laws.power_spec _ _).mp m))
        (iso.unscale _ (ca.2.2.1.2 _ m).1) bt
    have choose : ∃ a, V.mem a U ∧ V.mem s (V.app E a) ∧ ¬ V.mem q (V.app F a) := by
      by_cases inside : Interior V r ∧ Interior V q
      · obtain ⟨u,bu⟩ := inverse_ratio inside.1
        obtain ⟨t,bt⟩ := inverse_ratio inside.2
        have above : SignedAbove V x t := ⟨bt.valid.1,_,bu.valid.1,
          fun m => nr ((phi_test cx ph bu).mpr m),(bridge_order bu bt).mpr lt⟩
        obtain ⟨a,ma,sm,_,v,sv,nv,vl⟩ := (meets s ms).2 t above
        have ce := (iso.signed _).mp (me.2 _ (cu.1 _ ma)).1
        exact ⟨a,ma,sm,fun m => nv (ce.2.2.2 _ _ sv ((eq a ma bt).mpr m) vl)⟩
      obtain ⟨a,ma,sm⟩ := (meets s ms).1
      have cy' := chart_normal ca ((V.laws.power_spec _ _).mp (cu.1 _ ma))
      exact ⟨a,ma,sm,fun m => inside
        ⟨normal_mem cy' (cy'.1.2.2 _ _ pr m lt),normal_mem cy' m⟩⟩
    obtain ⟨a,ma,sm,nq⟩ := choose
    exact ⟨a,_,ma,fun _ m => (V.laws.empty_spec _ m).elim,(ca.2.2.1.2 _ (cu.1 _ ma)).2,
      (eq a ma br).mp sm,nq⟩
  rintro ⟨a,ma,rfl⟩ s ms
  exact ⟨⟨a,ma,ms⟩,fun _ above => ⟨a,ma,ms,above⟩⟩

end
end IU11122
