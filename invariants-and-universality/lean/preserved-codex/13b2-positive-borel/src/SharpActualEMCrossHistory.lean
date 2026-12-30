import SharpActualEMCrossHull
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- A first level escaping N can only arise at a nonempty marked
successor. The search for that first level includes the endpoint i. -/
theorem sharp_actual_em_cross_history {V : ZFCModel.{0}} {A i K N : V.obj}
    (oi : V.Ordinal i) (level : relativeLast V (sharpMarkedDefBase V A) i K)
    (zn : V.mem V.empty N)
    (step : ∀ b X Z, V.mem b i → relativeLast V (sharpMarkedDefBase V A) b X →
      relativeLast V (sharpMarkedDefBase V A) (V.succ b) Z →
      sharpLiteralMarkedDef V A X Z → X ≠ V.empty → V.mem V.empty X →
      V.sub X N → V.sub Z N) : V.sub K N := by
  obtain ⟨F,hist,last⟩ := level
  have os := sharp_em_succ_ordinal oi
  have stages := sharp_actual_em_history_stages oi hist
  have original := hist
  obtain ⟨_,_,rfl,m,rule⟩ := hist
  have prior (b X) (bs : V.mem b (V.succ i)) (bx : V.atPair F b X) :
      relativeLast V (sharpMarkedDefBase V A) b X := by
    have ob := ord_mem os bs
    obtain ⟨H,hh⟩ := sharp_actual_marked_history_base V A b ob
    have bb := (V.mem_succ b b).mpr (.inr rfl)
    have same := relative_history_coherent ob oi (fun Y U W l r => by
      obtain ⟨_,_,one⟩ := sharp_marked_def_base_exists_unique V A Y
      exact (one U l).trans (one W r).symm) hh original b bb bs
    refine ⟨H,hh,?_⟩
    obtain ⟨_,_,rfl,hm,_⟩ := hh
    exact (same.trans (map_at m bx)) ▸ (hm.2 _ bb).2
  obtain ⟨D,read⟩ := V.cut (V.succ i) (push F (V.env N))
    (fun s => ∃ Z z, V.atPair (s 1) (s 0) Z ∧ V.mem z Z ∧ ¬ V.mem z (s 2)) (by int16410)
  change ∀ h, V.mem h D ↔ V.mem h (V.succ i) ∧
    ∃ Z z, V.atPair F h Z ∧ V.mem z Z ∧ ¬ V.mem z N at read
  intro x xk
  apply Classical.byContradiction
  intro out
  have bad := (read i).mpr ⟨(V.mem_succ _ _).mpr (.inr rfl),K,x,last,xk,out⟩
  obtain ⟨h,hd,least⟩ := V.laws.foundation D (nonempty_set bad)
  obtain ⟨hs,Z,z,hz,zz,escape⟩ := (read h).mp hd
  have good (b X) (bh : V.mem b h) (bx : V.atPair F b X) : V.sub X N :=
    fun y yx => Classical.byContradiction fun yn =>
      least b bh ((read b).mpr ⟨os.1 _ hs _ bh,X,y,bx,yx,yn⟩)
  apply escape
  by_cases suc : ∃ b, V.mem b h ∧ h = V.succ b
  · obtain ⟨b,bh,e⟩ := suc
    have bi : V.mem b i := ((V.mem_succ _ _).mp hs).elim
      (fun hi => oi.1 _ hi _ bh) (fun hi => hi ▸ bh)
    have bs := os.1 _ hs _ bh
    have bx := (m.2 _ bs).2
    rcases (rule _ _ hz).1 b _ bh e bx with ⟨_,single⟩|⟨ne,lit⟩
    · rw [single] at zz
      exact (((V.laws.pair_spec _ _ _).mp zz).elim id id).symm ▸ zn
    have tr := (stages _ bs _ bx).1
    have zero : V.mem V.empty (V.app F b) := by
      obtain ⟨y,yx,minimal⟩ := V.laws.foundation _ ne
      have ze : y = V.empty := V.laws.ext _ _ fun u =>
        ⟨fun uy => (minimal u uy (tr _ yx _ uy)).elim,
         fun u0 => (V.laws.empty_spec _ u0).elim⟩
      exact ze ▸ yx
    exact step b _ Z bi (prior b _ bs bx) (e ▸ prior h Z hs hz)
      lit ne zero (good b _ bh bx) z zz
  · obtain ⟨b,X,bh,bx,zx⟩ := ((rule _ _ hz).2 suc z).mp zz
    exact good b X bh bx z zx

end IU13B2.Dyadic.InternalTree.Loom
