import IU11121RowsComparison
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


theorem tensor_positive (prod : CutProduct V x y z) (nx : x ≠ V.empty) (ny : y ≠ V.empty) :
    z ≠ V.empty := by
  obtain ⟨m,hm,hit⟩ := threshold_inside prod.1 nx
  obtain ⟨n,hn,read⟩ := threshold_inside prod.2.1 ny
  have hp := add_pos hm hn
  have a : 1 ≤ idx V x (m+n) := below_max prod.1 hp
    (prod.1.2.2 _ _ (positive N.one_pos hp) hit ((frac_lt hp hm).mpr (by
      rw [one_mul,one_mul];exact plus_incr m hn)))
  have b : 1 ≤ idx V y (m+n) := below_max prod.2.1 hp
    (prod.2.1.2.2 _ _ (positive N.one_pos hp) read ((frac_lt hp hn).mpr (by
      rw [one_mul,one_mul,add_comm];exact plus_incr n hm)))
  let M := m+n
  have c : 1 ≤ idx V x M * idx V y M :=
    ge_one (mul_pos (N.one_pos.trans_le a) (N.one_pos.trans_le b))
  have lt : 1*(M*M) < idx V x M * idx V y M * (M*M+1) := by
    rw [one_mul]
    exact (plus_incr (M*M) N.one_pos).trans_le
      (by simpa using mul_le_mul_of_nonneg_right c (N.nonneg (M*M+1)))
  have pos := (prod.2.2.2 _ _ N.one_pos (next_pos (M*M))).mpr ⟨_,hp,lt⟩
  intro eq
  rw [eq] at pos
  exact V.laws.empty_spec _ pos

theorem tensor_empty (prod : CutProduct V x y z) (emp : x = V.empty ∨ y = V.empty) :
    z = V.empty := by
  apply empty_bound (V := V)
  intro q hit
  obtain ⟨α,β,ha,hb,rfl⟩ := read_pos (prod.2.2.1.2.1 _ hit).1
  obtain ⟨M,hm,lt⟩ := (prod.2.2.2 _ _ ha hb).mp hit
  rcases emp with rfl|rfl
  · rw [idx_zero V hm prod.1,zero_mul,zero_mul] at lt
    exact ((N.nonneg _).not_gt lt).elim
  rw [idx_zero V hm prod.2.1,mul_zero,zero_mul] at lt
  exact ((N.nonneg _).not_gt lt).elim

theorem null_query (law : Law V i b μ p d ρ) (ma : V.mem a d)
    (zero : V.app ρ a = V.empty) (ms : V.mem s b) (qu : SectionQuery V i μ a q s) :
    V.app μ s = V.empty := by
  have pr := law.1.2.1
  by_contra pos
  have some : ∃ x, V.mem x s := by
    by_contra no
    have se : s = V.empty := empty_bound (V := V) (fun x mx => (no ⟨x,mx⟩).elim)
    exact pos (se.symm ▸ pr.2.2.2.1)
  obtain ⟨x,mx⟩ := some
  have xi := event_subset pr.1 ms _ mx
  obtain ⟨f,mf,hf⟩ := sections pr.1 law.2.1 ma
  have hit := (query_at pr qu xi (mf.2 _ xi).1 (hf _ xi)).mp mx
  obtain ⟨α,β,ha,hb,rfl⟩ := read_pos ((pr.2.2.1 _ (mf.2 _ xi).1).2.1 _ hit).1
  obtain ⟨w,wt⟩ := low_set α β
  have le (j v) (mj : V.mem j s) (sec : SectionAt V.toSets i a j v) : V.sub w (V.app μ v) := by
    have ji := event_subset pr.1 ms _ mj
    have mv := section_measured law ma ji sec
    have read := (query_at pr qu ji mv sec).mp mj
    intro z mz
    obtain ⟨h,less⟩ := (wt _).mp mz
    exact (pr.2.2.1 _ mv).2.2 _ _ h read less
  obtain ⟨v,mv,_,eq⟩ := ray_mass law.1 (weight_cut hb wt) (fun z mz =>
    IU11122.measure_mono pr (mf.2 _ xi).1 pr.1.2.1 (event_subset pr.1 (mf.2 _ xi).1)
      _ (le _ _ mx (hf _ xi) z mz))
  obtain ⟨e,me,pe⟩ := panel_event law ma ms
  obtain ⟨t,ht⟩ := V.cartesian s v
  have sub : V.sub (V.app ρ t) (V.app ρ e) := section_comparison law ma true _ _ _ _ ms mv pe ht
    (fun j S mj sec => by change V.sub (V.app μ v) _;rw [eq];exact le j S mj sec)
  have small := IU11122.measure_mono law.2.2.1 me ma (fun _ m => ((pe _).mp m).1)
  rw [zero] at small
  exact tensor_positive (law.2.2.2.1 _ _ _ ms mv ht) pos (by rw [eq];exact weight_pos ha hb wt)
    (empty_bound (V := V) (fun _ m => small _ (sub _ m)))

end
end IU11121.Spectra.FreshRows
