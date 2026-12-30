import IU13BNativeRule5DeriveCompare
import IU13BNativeRule5DeriveScoped

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}


def derivedBinaryMask (V : ZFCModel.{0}) (eq : Bool) (U K f g B : V.obj) :=
  ∀ z, V.mem z U → (V.mem z B ↔ V.Map z V.two K ∧
    ∃ i, V.mem i K ∧ ∃ j, V.mem j K ∧ ∃ u, V.mem u U ∧ ∃ v, V.mem v U ∧
      V.atPair z V.empty i ∧ V.atPair z V.one j ∧ V.atPair f i u ∧ V.atPair g j v ∧
      derivedCompare V eq u v)

theorem derived_binary_mask_unique {eq : Bool} {U K f g B C : V.obj}
    (tr : V.isTrans U) (bu : V.mem B U) (cu : V.mem C U)
    (b : derivedBinaryMask V eq U K f g B) (c : derivedBinaryMask V eq U K f g C) : B = C := by
  apply V.laws.ext
  intro z
  have rw' (zu : V.mem z U) := (b z zu).trans (c z zu).symm
  exact ⟨fun zb => (rw' (tr _ bu _ zb)).mp zb,fun zc => (rw' (tr _ cu _ zc)).mpr zc⟩

theorem derived_binary_seed_unique {S K z a b : V.obj}
    (stock : SupportStock V V.two K S) (zs : V.mem z S)
    (za : V.atPair z V.empty a) (zb : V.atPair z V.one b) :
    z = binarySeed V a b := by
  have m := supportMap_iff.mp ((stock _).mp zs)
  apply V.laws.ext
  intro t
  constructor
  · intro tz
    obtain ⟨i,ii,rfl⟩ := m.1 _ tz
    rcases (V.mem_succ _ _).mp ii with io|rfl
    · have eq := ((V.mem_succ _ _).mp io).resolve_left (V.laws.empty_spec _)
      subst i
      rw [map_at m za]
      exact (binary_entries V a b).1
    · rw [map_at m zb]
      exact (binary_entries V a b).2
  · intro p
    rcases (V.laws.pair_spec _ _ _).mp p with rfl|rfl
    · exact za
    · exact zb

/-- The equality and membership masks are actual sets of binary
supports. The domains may be proper subsets of τ. -/
theorem derive_binary_mask (eq : Bool) {U τ D G A f g S : V.obj}
    (tr : V.isTrans U) (fu : V.mem f U) (gu : V.mem g U)
    (dm : V.sub D τ) (gm : V.sub G τ) (fmap : V.Map f D A) (gmap : V.Map g G A)
    (stock : SupportStock V V.two τ S) :
    ∃ B, V.sub B S ∧ derivedBinaryMask V eq U τ f g B ∧
      ∀ x y, V.mem (binarySeed V x y) B ↔ derivedRelation V eq f g x y := by
  obtain ⟨B,r⟩ := V.cut S (push τ (push U (push V.empty (push V.one (push f (V.env g))))))
    (fun s => ∃ i, V.mem i (s 1) ∧ ∃ j, V.mem j (s 1) ∧
      ∃ u, V.mem u (s 2) ∧ ∃ v, V.mem v (s 2) ∧ V.atPair (s 0) (s 3) i ∧
      V.atPair (s 0) (s 4) j ∧ V.atPair (s 5) i u ∧ V.atPair (s 6) j v ∧ derivedCompare V eq u v)
    (by cases eq <;> simp only [derivedCompare, ite_true, Bool.false_eq_true, ite_false] <;> sets16410)
  change ∀ z, V.mem z B ↔ V.mem z S ∧ ∃ i, V.mem i τ ∧ ∃ j, V.mem j τ ∧
    ∃ u, V.mem u U ∧ ∃ v, V.mem v U ∧ V.atPair z V.empty i ∧ V.atPair z V.one j ∧
      V.atPair f i u ∧ V.atPair g j v ∧ derivedCompare V eq u v at r
  refine ⟨B,fun _ zb => ((r _).mp zb).1,fun z _ => (r z).trans
    (and_congr ((stock z).trans supportMap_iff) Iff.rfl),?_⟩
  intro x y
  rw [r]
  constructor
  · rintro ⟨zs,i,_,j,_,u,_,v,_,zi,zj,fi,gj,rel⟩
    have m := supportMap_iff.mp ((stock _).mp zs)
    have eqi := (map_at m zi).symm.trans (map_at m (binary_entries V x y).1)
    have eqj := (map_at m zj).symm.trans (map_at m (binary_entries V x y).2)
    subst i j
    exact ⟨u,v,fi,gj,rel⟩
  · rintro ⟨u,v,fx,gy,rel⟩
    have xk := dm _ (pair_domain fmap fx).1
    have yk := gm _ (pair_domain gmap gy).1
    exact ⟨binary_in_stock stock xk yk,x,xk,y,yk,u,derived_edge_mem tr fu fx,
      v,derived_edge_mem tr gu gy,(binary_entries V x y).1,(binary_entries V x y).2,fx,gy,rel⟩

end IU13B1.RankClock.Rule5
