import IU13BNativeMSCandidateLimit

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Skipped IU13B1.Large
variable {M : ZFCModel.{0}}

def WeakCandidateStage (M : ZFCModel.{0}) (π H l r w j n z a : M.obj) :=
  M.mem j w ∧ M.mem n w ∧ M.sub j n ∧
  (∃ m, M.atPair H j m ∧ M.sub m n) ∧ M.sub z n ∧ M.sub a n ∧
  ObservedGameInputs M π l r z a n

def WeakStageKey (M : ZFCModel.{0}) (s j n z a : M.obj) :=
  ∃ v u, v = M.ordered z a ∧ u = M.ordered n v ∧ s = M.ordered j u

theorem weak_stage_key_unique {s j n z a j' n' z' a' : M.obj}
    (x : WeakStageKey M s j n z a) (y : WeakStageKey M s j' n' z' a') :
    j = j' ∧ n = n' ∧ z = z' ∧ a = a' := by
  obtain ⟨_,_,rfl,rfl,rfl⟩ := x
  obtain ⟨_,_,rfl,rfl,r⟩ := y
  obtain ⟨e,s⟩ := ordered_inj (M := M) r
  obtain ⟨f,t⟩ := ordered_inj (M := M) s
  obtain ⟨g,h⟩ := ordered_inj (M := M) t
  exact ⟨e,f,g,h⟩

theorem actual_visible_candidate_stage_stock (M : ZFCModel.{0}) (π H l r : M.obj) :
    ∃ S, ∀ s, M.mem s S ↔ ∃ j n z a, WeakStageKey M s j n z a ∧
      WeakCandidateStage M π H l r M.omega j n z a := by
  obtain ⟨P,p⟩ := M.cartesian (M.power M.omega) (M.power M.omega)
  obtain ⟨Q,q⟩ := M.cartesian M.omega P
  obtain ⟨W,w⟩ := M.cartesian M.omega Q
  obtain ⟨S,s⟩ := M.cut W (push π (push H (push l (push r (push M.omega
    (push M.empty (push M.one (M.env M.two))))))))
    (fun v => ∃ j n z a, WeakStageKey M (v 0) j n z a ∧
      M.mem j (v 5) ∧ M.mem n (v 5) ∧ M.sub j n ∧
      (∃ m, M.atPair (v 2) j m ∧ M.sub m n) ∧ M.sub z n ∧ M.sub a n ∧
      (∀ k b, M.mem k n → M.mem b n →
        (Address M (v 1) (v 6) k b → (M.mem k (v 3) ↔ M.mem b a)) ∧
        (Address M (v 1) (v 7) k b → (M.mem k (v 4) ↔ M.mem b a)) ∧
        (Address M (v 1) (v 8) k b → (M.mem k z ↔ M.mem b a))))
    (by unfold WeakStageKey Address; sets16410)
  change ∀ x, M.mem x S ↔ M.mem x W ∧ ∃ j n z a,
    WeakStageKey M x j n z a ∧ WeakCandidateStage M π H l r M.omega j n z a at s
  refine ⟨S,fun x => (s x).trans ⟨And.right,?_⟩⟩
  rintro ⟨j,n,z,a,⟨_,_,rfl,rfl,rfl⟩,h⟩
  have zr : real M z := (M.laws.power_spec _ _).mpr
    fun k kz => M.omega_ord.1 _ h.2.1 _ (h.2.2.2.2.1 _ kz)
  have ar : real M a := (M.laws.power_spec _ _).mpr
    fun k ka => M.omega_ord.1 _ h.2.1 _ (h.2.2.2.2.2.1 _ ka)
  exact ⟨(w _).mpr ⟨_,_,h.1,(q _).mpr ⟨_,_,h.2.1,(p _).mpr ⟨_,_,zr,ar,rfl⟩,rfl⟩,rfl⟩,
    _,_,_,_,⟨_,_,rfl,rfl,rfl⟩,h⟩

theorem actual_witness_has_arbitrarily_deep_stage {π H l r z a : M.obj}
    (grid : Grid M π) (hm : M.Map H M.omega M.omega)
    (h : Inputs M π l r z a) {j n : M.obj}
    (jw : M.mem j M.omega) (nw : M.mem n M.omega)
    (depth : M.sub j n) (width : M.sub (M.app H j) n) :
    ∃ z₀ a₀, WeakCandidateStage M π H l r M.omega j n z₀ a₀ ∧
      same M n z z₀ ∧ same M n a a₀ := by
  obtain ⟨z₀,zd⟩ := M.cut n (M.env z) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  obtain ⟨a₀,ad⟩ := M.cut n (M.env a) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  change (∀ k, M.mem k z₀ ↔ M.mem k n ∧ M.mem k z) at zd
  change (∀ k, M.mem k a₀ ↔ M.mem k n ∧ M.mem k a) at ad
  have zs : same M n z z₀ := fun k kn => ((zd k).trans (and_iff_right kn)).symm
  have as' : same M n a a₀ := fun k kn => ((ad k).trans (and_iff_right kn)).symm
  have c := (observed_game_inputs_is_prefix_local (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    zs as').mp ((actual_inputs_iff_all_observed grid).mp h _ nw)
  exact ⟨z₀,a₀,⟨jw,nw,depth,⟨_,(hm.2 _ jw).2,width⟩,
    (fun k kz => ((zd k).mp kz).1),(fun k ka => ((ad k).mp ka).1),c⟩,zs,as'⟩

end IU13B1.NativeProjection
