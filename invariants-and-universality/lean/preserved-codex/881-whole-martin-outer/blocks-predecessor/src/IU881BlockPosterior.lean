import IU881BlockWeights
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

def raw (m : Nat) (a c : N M) := law d (IU882.C M) m a c

def post (X : M.obj) (j a : N M) (z : Real M) :=
  fraction M (prefixWeight d a z) (mass d X a z) (defaultBit j)

theorem postV (e : V A f) (t : Num A j) (u : Num A i) (v : RV A y) :
    V A (fun s => post d (f s) (j s) (i s) (y s)) :=
  fractionV (prefixWeightV d u v) (massV d e u v) (V.ite (t.eq (Num.const 0)) (V.const _) (V.const _))

theorem post_flip (n j a : N M) : post d (indexClass d n j) j a = flipPosterior d n a j := rfl

theorem raw_unit (ad : AD M) (h : Level k a) (v : belowWord m a c) : UnitRail M (raw d m a c) :=
  law_unit d ad (actualBorel_sigma M).2.1 h v

theorem raw_one (ad : AD M) (h : Level k a) (m : Nat) (z : Real M) :
    treeSum m a (fun c => raw d m a c z) = CutOne M :=
  law_one d ad (actualBorel_sigma M).2.1 h m z

theorem raw_product (ad : AD M) (h : Level k a) (v : belowWord m a c) (z : Real M) :
    CutMul M (prefixWeight d a z) (raw d m a c z) = prefixWeight d c z := by
  have g := law_product d ad (actualBorel_sigma M).2.1 h v z
  rw [mass_top,mass_top] at g
  exact g

theorem raw_zero (ad : AD M) (h : Level k a) (v : belowWord m a c)
    (r : prefixWeight d a z = M.empty) :
    prefixWeight d c z = M.empty ∧ raw d m a c z = mesh (width M m) := by
  rw [← mass_top] at r
  have u := law_zero d ad (actualBorel_sigma M).2.1 h v r
  rw [mass_top] at u
  exact u

theorem raw_test (ad : AD M) (h : Level k a) (v : belowWord m a c) (u : M.mem E (ActualBorel M)) :
    railIntegral (onTape d (raw d m a c)) d.μ (historyEvent d a E) =
      read M d.μ (historyEvent d c E) := by
  have g := law_test d ad (actualBorel_sigma M).2.1 h v u
  unfold marked at g
  rw [meet_top (prefix_borel a),meet_top (prefix_borel c)] at g
  exact g

theorem post_pair (ad : AD M) (e : M.mem X (ActualBorel M)) (a : N M) (z : Real M) :
    unitPair M (prefixWeight d a z) (mass d X a z) :=
  ⟨(prefix_unit d ad a).r.cut z,(mass_unit d ad e a).r.cut z,subNil _,
    probability_mono (section_probability d (kernel_at_data d ad) z)
      (marked_borel a e) (prefix_borel a) (fun _ v => ((tapeMeet_spec _ _ _).mp v).1),
    (prefix_unit d ad a).b z⟩

theorem post_unit (ad : AD M) (e : M.mem X (ActualBorel M)) (j a : N M) :
    UnitRail M (post d X j a) :=
  fraction_unit (prefix_unit d ad a).r (mass_unit d ad e a).r
    (post_pair d ad e a) (defaults j).1 (defaults j).2

theorem post_product (ad : AD M) (e : M.mem X (ActualBorel M)) (j a : N M) (z : Real M) :
    CutMul M (prefixWeight d a z) (post d X j a z) = mass d X a z :=
  fraction_product (post_pair d ad e a z) (defaults j).1

theorem post_zero (ad : AD M) (e : M.mem X (ActualBorel M)) (j a : N M)
    (r : prefixWeight d a z = M.empty) :
    mass d X a z = M.empty ∧ post d X j a z = defaultBit j :=
  ⟨(ratio_zero (post_pair d ad e a z) r).1,ite_eq_left r⟩

theorem post_test (ad : AD M) (e : M.mem X (ActualBorel M)) (j a : N M) (u : M.mem E (ActualBorel M)) :
    railIntegral (onTape d (post d X j a)) d.μ (historyEvent d a E) =
      read M d.μ (markedTest d (marked M a X) E) := by
  refine (marked_transport d ad (prefix_borel a) u (post_unit d ad e j a)).trans ?_
  change railIntegral (fun z => CutMul M (prefixWeight d a z) (post d X j a z)) _ _ = _
  rw [show (fun z => CutMul M (prefixWeight d a z) (post d X j a z)) =
    mass d X a from funext (post_product d ad e j a)]
  exact (observation_tested_event d ad u (marked_borel a e)).1

end IU881.Freeze.Block
