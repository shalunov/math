import IU13BNativeMSModelCurry
import IU13BNativeMSPrefixDef

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Skipped IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_full_candidate_pair_stock {π l r k U : M.obj}
    (grid : Grid M π) (ok : M.Ordinal k) (wk : M.mem M.omega k) (hu : Ultra M k U) :
    ∃ I, Small M k I ∧ ∀ x, M.mem x I ↔
      ∃ z a, real M z ∧ real M a ∧ x = M.ordered z a ∧ Inputs M π l r z a := by
  obtain ⟨P,p⟩ := M.cartesian (M.power M.omega) (M.power M.omega)
  obtain ⟨I,v⟩ := M.cut P (push π (push l (push r (push M.omega
    (push M.empty (push M.one (M.env M.two)))))))
    (fun s => ∃ z a, s 0 = M.ordered z a ∧ ∀ n, M.mem n (s 4) →
      ∀ k b, M.mem k n → M.mem b n →
        (Address M (s 1) (s 5) k b → (M.mem k (s 2) ↔ M.mem b a)) ∧
        (Address M (s 1) (s 6) k b → (M.mem k (s 3) ↔ M.mem b a)) ∧
        (Address M (s 1) (s 7) k b → (M.mem k z ↔ M.mem b a)))
    (by unfold Address; sets16410)
  change ∀ x, M.mem x I ↔ M.mem x P ∧ ∃ z a,
    x = M.ordered z a ∧ ∀ n, M.mem n M.omega → ObservedGameInputs M π l r z a n at v
  have sm := complete_free_measure_powerset_small hu ok wk (M.laws.power_spec M.omega)
  obtain ⟨d,dk,inD⟩ := small_product ok wk sm sm p
  refine ⟨I,⟨d,dk,IU16410.ZFCModel.trans (sub_bound (fun x hx => ((v x).mp hx).1)) inD⟩,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨hp,z,a,rfl,h⟩ := (v _).mp hx
    obtain ⟨z',a',zr,ar,e⟩ := (p _).mp hp
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact ⟨_,_,zr,ar,rfl,(actual_inputs_iff_all_observed grid).mpr h⟩
  · rintro ⟨z,a,zr,ar,rfl,h⟩
    exact (v _).mpr ⟨(p _).mpr ⟨_,_,zr,ar,rfl⟩,_,_,rfl,(actual_inputs_iff_all_observed grid).mp h⟩

theorem full_rejection_word_family {π i q T F I : M.obj}
    (shape : ∀ s, M.mem s I → ∃ z a, s = M.ordered z a) :
    ∃ Q, M.Map Q I (M.power F) ∧
      ∀ z a, M.mem (M.ordered z a) I →
        PassingWords M F π i q T M.omega M.empty a M.empty M.empty (M.app Q (M.ordered z a)) := by
  obtain ⟨R,r⟩ := M.relate I (M.power F)
    (push F (push π (push i (push q (push T (push M.omega (push M.one (M.env M.empty))))))))
    (fun s => ∃ z a, s 0 = M.ordered z a ∧ ∀ w, M.mem w (s 1) ↔
      DefMSPassing M (s 2) (s 3) (s 4) (s 5) (s 6) a (s 7) (s 8) (s 9) w)
    (by unfold DefMSPassing DefMSPartial SupportMap ObservedGuard Address PairAt; sets16410)
  change M.Rel I (M.power F) R (fun s Q => ∃ z a, s = M.ordered z a ∧ ∀ w, M.mem w Q ↔
    DefMSPassing M F π i q T a M.omega M.one M.empty w) at r
  obtain ⟨Q,qm,read⟩ := select r (by
    intro s si
    obtain ⟨z,a,rfl⟩ := shape _ si
    obtain ⟨Q,h⟩ := exists_passingWords M F π i q T M.omega M.empty a M.empty M.empty
    exact ⟨Q,(M.laws.power_spec _ _).mpr (fun w wq => ((h _).mp wq).1),
      _,_,rfl,fun w => (def_ms_passing_exact h).symm⟩)
  refine ⟨Q,qm,fun z a si => ?_⟩
  obtain ⟨z',a',e,h⟩ := read _ si
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  intro w
  obtain ⟨Q₀,q₀⟩ := exists_passingWords M F π i q T M.omega M.empty a M.empty M.empty
  exact (h w).trans ((def_ms_passing_exact q₀).trans (q₀ w))

end IU13B1.NativeProjection
