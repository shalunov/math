import IU13BNativeGridPutRow
import IU13BNativeInputWindows

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

open IU16410 IU16410.ZFCModel IU13B.ModelBT.Wadge
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Skipped

namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}} {π i m n u v raw : M.obj}

def RawOverwriteBits (M : ZFCModel.{0}) (π i m n u v raw : M.obj) :=
  (∀ k, M.mem k m → (¬∃ j, Address M π i j k) → (M.mem k u ↔ M.mem k raw)) ∧
  ∀ j k, M.mem j n → Address M π i j k → (M.mem j v ↔ M.mem k raw)

private theorem address_output (grid : Grid M π) {j k l : M.obj}
    (a : Address M π i j k) (b : Address M π i j l) : k = l := by
  obtain ⟨_,_,pm,_⟩ := grid
  exact (map_at pm (address_iff.mp a)).symm.trans (map_at pm (address_iff.mp b))

private theorem address_column (grid : Grid M π) {j k : M.obj}
    (a : Address M π i j k) : M.mem j M.omega := by
  obtain ⟨P,pp,pm,_⟩ := grid
  obtain ⟨i₀,j₀,_,jw,e⟩ := (pp _).mp (pair_domain pm (address_iff.mp a)).1
  exact (ordered_inj (M := M) e).2.symm ▸ jw

theorem overwrite_support_iff (grid : Grid M π) (iw : M.mem i M.omega)
    (mw : M.mem m M.omega) (nw : M.mem n M.omega) (rawR : real M raw) :
    RawOverwriteBits M π i m n u v raw ↔
      ∃ a w, real M a ∧ real M w ∧ same M m u a ∧ same M n v w ∧
        PutRow M M.omega π i a w raw := by
  constructor
  · rintro ⟨source,overwrite⟩
    obtain ⟨a,cut⟩ := M.cut M.omega (push m (push u (M.env raw)))
      (fun s => (M.mem (s 0) (s 1) ∧ M.mem (s 0) (s 2)) ∨
        (¬M.mem (s 0) (s 1) ∧ M.mem (s 0) (s 3))) (by sets16410)
    obtain ⟨w,read⟩ := M.cut M.omega (push π (push i (M.env raw)))
      (fun s => ∃ k, Address M (s 1) (s 2) (s 0) k ∧ M.mem k (s 3))
      (by unfold Address; sets16410)
    change ∀ k, M.mem k a ↔ M.mem k M.omega ∧
       ((M.mem k m ∧ M.mem k u) ∨ (¬M.mem k m ∧ M.mem k raw)) at cut
    change ∀ j, M.mem j w ↔ M.mem j M.omega ∧
      ∃ k, Address M π i j k ∧ M.mem k raw at read
    have ar : real M a := (M.laws.power_spec _ _).mpr (fun k h => ((cut k).mp h).1)
    have wr : real M w := (M.laws.power_spec _ _).mpr (fun j h => ((read j).mp h).1)
    refine ⟨a,w,ar,wr,?_,?_,?_⟩
    · intro k km
      simp [cut k,km,M.omega_ord.1 _ mw _ km]
    · intro j jn
      obtain ⟨k,kw,ad⟩ := grid.total iw (M.omega_ord.1 _ nw _ jn)
      refine (overwrite j k jn ad).trans ⟨fun h => (read _).mpr ⟨M.omega_ord.1 _ nw _ jn,k,ad,h⟩,?_⟩
      intro h
      obtain ⟨_,k',ad',hit⟩ := (read _).mp h
      have eq := address_output grid ad ad'
      exact eq.symm ▸ hit
    · intro k
      refine ⟨?_,?_⟩
      · intro kr
        have kw := (M.laws.power_spec _ _).mp rawR _ kr
        refine ⟨kw,?_⟩
        by_cases row : ∃ j, Address M π i j k
        · obtain ⟨j,ad⟩ := row
          exact .inl ⟨j,(read _).mpr ⟨address_column grid ad,k,ad,kr⟩,ad⟩
        · refine .inr ⟨(cut _).mpr ⟨kw,?_⟩,row⟩
          by_cases km : M.mem k m
          · exact .inl ⟨km,(source _ km row).mpr kr⟩
          · exact .inr ⟨km,kr⟩
      · rintro ⟨_,⟨j,jw,ad⟩|⟨ka,row⟩⟩
        · obtain ⟨_,k',ad',kr⟩ := (read _).mp jw
          exact (address_output grid ad ad').symm ▸ kr
        · rcases ((cut k).mp ka).2 with ⟨km,ku⟩|⟨_,kr⟩
          · exact (source k km row).mp ku
          · exact kr
  · rintro ⟨a,w,ar,wr,au,wv,p⟩
    refine ⟨?_,?_⟩
    · intro k km notRow
      have kw := M.omega_ord.1 _ mw _ km
      exact (au _ km).trans ((p k).trans (and_iff_right kw)
        |>.trans ⟨fun q => q.elim (fun ⟨j,_,h⟩ => (notRow ⟨j,h⟩).elim) And.left,
          fun q => .inr ⟨q,notRow⟩⟩).symm
    · intro j k jn ad
      exact (wv _ jn).trans ((put_row_written grid iw p _ (M.omega_ord.1 _ nw _ jn)).trans
        (read_grid grid ad))

end IU13B1.NativeProjection
