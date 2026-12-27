import IU11121RowsFold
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


def Band (V : ZFCModel.{0}) (f u s z : V.obj) :=
  (u = V.empty → ∀ j, V.mem j s → ¬ V.mem (V.app f j) z) ∧
  (u ≠ V.empty → ∃ j, V.mem j s ∧ ¬ V.mem (V.app f j) z)

def Charge (V : ZFCModel.{0}) (f o u s z : V.obj) :=
  (u = V.empty → ∀ j, V.mem j s → V.mem (V.app f j) o → RatLT V.toSets z (V.app f j)) ∧
  (u ≠ V.empty → ∃ j, V.mem j s ∧ (V.mem (V.app f j) o → RatLT V.toSets z (V.app f j)))

theorem band_event (lb : Leb V.toSets i b μ) (sq : ProdSet V.toSets V.omega V.omega Q)
    (mf : V.Map f V.omega Q) (onto : V.Onto f V.omega Q)
    (fin : FiniteSubset V.toSets s V.omega) (u : V.obj) :
    ∃ a, V.mem a b ∧ LowerSet V i a ∧
      (∀ z, V.mem z i → (V.mem z a ↔ Band V f u s z)) ∧
      ∀ z, V.mem z (V.app μ i) → (V.mem z (V.app μ a) ↔ Charge V f (V.app μ i) u s z) := by
  obtain ⟨T,hT⟩ := V.relate V.omega i (V.env f)
    (fun z => ∃ q, V.atPair (z 2) (z 0) q ∧ ¬ V.mem q (z 1)) (by sets16410)
  obtain ⟨P,hP⟩ := V.relate V.omega (V.app μ i) (push f (V.env (V.app μ i)))
    (fun z => ∃ q, V.atPair (z 2) (z 0) q ∧ (V.mem q (z 3) → RatLT V.toSets (z 1) q))
    (by repeat' first | apply dLt | apply D.some | apply D.atPair | apply D.both | apply D.imp | apply D.atom)
  have tt (j z) (mj : V.mem j V.omega) (mz : V.mem z i) :
      V.atPair T j z ↔ ¬ V.mem (V.app f j) z := by
    rw [rel_all hT]
    exact ⟨fun ⟨_,_,_,e,h⟩ => (map_at mf e).symm ▸ h,fun h => ⟨mj,mz,_,(mf.2 _ mj).2,h⟩⟩
  have pp (j z) (mj : V.mem j V.omega) (mz : V.mem z (V.app μ i)) :
      V.atPair P j z ↔ (V.mem (V.app f j) (V.app μ i) → RatLT V.toSets z (V.app f j)) := by
    rw [rel_all hP]
    exact ⟨fun ⟨_,_,_,e,h⟩ => (map_at mf e).symm ▸ h,fun h => ⟨mj,mz,_,(mf.2 _ mj).2,h⟩⟩
  have rows (j) (mj : V.mem j V.omega) :
      ∃ a, V.mem a b ∧ LowerSet V i a ∧
        (∀ z, V.mem z i → (V.mem z a ↔ V.atPair T j z)) ∧
        ∀ z, V.mem z (V.app μ i) → (V.mem z (V.app μ a) ↔ V.atPair P j z) := by
    obtain ⟨a,ma,h⟩ := query_event lb.1 sq mf onto (V.app f j)
    obtain ⟨e,de⟩ := difference V.laws i a
    have pr := lb.2.1
    have me := pr.1.2.2.1 _ _ _ pr.1.2.1 ma de
    have read (z) : V.mem z e ↔ V.mem z i ∧ ¬ V.mem (V.app f j) z :=
      (de z).trans (and_congr_right fun mz => not_congr (h _ mz))
    refine ⟨e,me,?_,fun z mz => by rw [read,tt _ _ mj mz,and_iff_right mz],?_⟩
    · exact fun _ _ mx my sub => (read _).mpr ⟨mx,fun hit => ((read _).mp my).2 (sub _ hit)⟩
    intro z mz
    rw [rejected_mass lb me read,pp _ _ mj mz,and_iff_right mz]
  obtain ⟨a,ma,da,xa,ya⟩ := fold_events lb rows fin u
  refine ⟨a,ma,da,?_,?_⟩
  · intro z mz
    rw [xa z mz]
    unfold FoldTest Band
    exact and_congr (imp_congr_right fun _ => forall_congr' fun j =>
      imp_congr_right fun mj => tt j z (fin.1 j mj) mz)
      (imp_congr_right fun _ => exists_congr fun j => and_congr_right fun mj => tt j z (fin.1 j mj) mz)
  intro z mz
  rw [ya z mz]
  unfold FoldTest Charge
  exact and_congr (imp_congr_right fun _ => forall_congr' fun j =>
    imp_congr_right fun mj => pp j z (fin.1 j mj) mz)
    (imp_congr_right fun _ => exists_congr fun j => and_congr_right fun mj => pp j z (fin.1 j mj) mz)

end
end IU11121.Spectra.FreshRows
