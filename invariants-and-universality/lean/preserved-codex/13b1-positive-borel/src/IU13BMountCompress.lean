import IU13BMountLosCut
import IU13BNativeMSOriginalExactTypedLevyNoGap
import IU13BNativeActualBinaryClass
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}

theorem lower_trace (o : M.Ordinal κ) (d : Inaccessible M δ) (m : M.Map f M.omega κ) :
    ∃ r, M.Map r M.omega δ ∧ ∀ i j, M.mem i M.omega → M.mem j M.omega →
      M.mem (M.app f i) (M.app f j) → M.mem (M.app r i) (M.app r j) := by
  obtain ⟨R,h⟩ := M.relate M.omega M.omega (M.env f)
    (fun s => ∃ a b, M.atPair (s 2) (s 0) a ∧ M.atPair (s 2) (s 1) b ∧ M.mem a b)
    (by sets16410)
  change M.Rel M.omega M.omega R (fun i j =>
    ∃ a b, M.atPair f i a ∧ M.atPair f j b ∧ M.mem a b) at h
  have wf : InternallyWellFounded M M.omega R := by
    rintro A s ⟨i,ia⟩
    obtain ⟨B,q⟩ := M.cut κ (push A (M.env f))
      (fun v => ∃ j, M.mem j (v 1) ∧ M.atPair (v 2) j (v 0)) (by sets16410)
    change ∀ a, M.mem a B ↔ M.mem a κ ∧ ∃ j, M.mem j A ∧ M.atPair f j a at q
    have t := m.2 _ (s _ ia)
    obtain ⟨u,ub,min⟩ := M.laws.foundation _ (nonempty_set ((q _).mpr ⟨t.1,_,ia,t.2⟩))
    obtain ⟨_,j,ja,rj⟩ := (q _).mp ub
    refine ⟨_,ja,?_⟩
    intro k ka kj
    obtain ⟨a,b,ak,bj,ab⟩ := (h.2 _ _ (s _ ka) (s _ ja)).mp kj
    rw [←map_at m bj,map_at m rj] at ab
    exact min _ ab ((q _).mpr ⟨o.1 _ ((q _).mp ub).1 _ ab,_,ka,ak⟩)
  have small : ¬ M.AtMost δ M.omega := fun h =>
    d.1.2 _ d.2.1 (IU16410.ZFCModel.antisymm (sub_bound (d.1.1.1 _ d.2.1)) h)
  obtain ⟨r,rm,v⟩ := internal_wf_rank_below_uniform_bound d.1.1 small wf
  exact ⟨_,rm,fun i j iw jw e => v _ _ jw iw
    ((h.2 _ _ iw jw).mpr ⟨_,_,(m.2 _ iw).2,(m.2 _ jw).2,e⟩)⟩

end Arena
end IU13B1.Neeman
