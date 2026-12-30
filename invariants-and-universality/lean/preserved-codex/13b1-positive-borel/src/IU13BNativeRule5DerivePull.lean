import IU13BNativeRule5DeriveSeeds

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}


/- The scoped predicates are those of IU13BNativeScopedLiteralSeedDecoders
and IU13BNativeScopedLiteralPullBank. -/
def ScopedUnaryCoordinate (V : ZFCModel.{0}) (Stock Base Zero Dec : V.obj) : Prop :=
  ∀ z, V.mem z Stock → ∀ a, V.mem a Base →
    (V.atPair Dec z a ↔ V.atPair z Zero a)

def ScopedBinaryCoordinate (V : ZFCModel.{0})
    (Stock Product Base Zero One Dec : V.obj) : Prop :=
  ∀ z, V.mem z Stock → ∀ q, V.mem q Product →
    (V.atPair Dec z q ↔ ∃ a, V.mem a Base ∧ ∃ b, V.mem b Base ∧
      q = V.ordered a b ∧ V.atPair z Zero a ∧ V.atPair z One b)

def ScopedLiteralPullBank (V : ZFCModel.{0}) (U Stock Tests Dec M : V.obj) : Prop :=
  ∀ B, V.mem B Tests → ∃ C, V.mem C U ∧ V.atPair M B C ∧
    ∀ z, V.mem z U → (V.mem z C ↔ V.mem z Stock ∧
      ∃ y, V.mem y U ∧ V.atPair Dec z y ∧ V.mem y B)

theorem make_unary_decoder {K S : V.obj} (stock : SupportStock V V.one K S) :
    ∃ D, V.Map D S K ∧ ScopedUnaryCoordinate V S K V.empty D := by
  obtain ⟨D,d⟩ := V.relate S K (V.env V.empty)
    (fun t => V.atPair (t 0) (t 2) (t 1)) (by int16410)
  change V.Rel S K D (fun z x => V.atPair z V.empty x) at d
  refine ⟨D,(d.map ?_).1,fun z zs x xk => d.2 _ _ zs xk⟩
  intro z zs
  exact ((stock _).mp zs).2 _ (at_top V V.empty)

theorem make_binary_decoder {K S P : V.obj} (stock : SupportStock V V.two K S)
    (prod : V.Product K K P) :
    ∃ D, V.Map D S P ∧ ScopedBinaryCoordinate V S P K V.empty V.one D := by
  obtain ⟨D,d⟩ := V.relate S P (push K (push V.empty (V.env V.one)))
    (fun t => ∃ a, V.mem a (t 2) ∧ ∃ b, V.mem b (t 2) ∧ t 1 = V.ordered a b ∧
      V.atPair (t 0) (t 3) a ∧ V.atPair (t 0) (t 4) b) (by sets16410)
  change V.Rel S P D (fun z q => ∃ a, V.mem a K ∧ ∃ b, V.mem b K ∧ q = V.ordered a b ∧
    V.atPair z V.empty a ∧ V.atPair z V.one b) at d
  refine ⟨D,(d.map ?_).1,fun z zs q qp => d.2 _ _ zs qp⟩
  intro z zs
  obtain ⟨a,ak,za,ua⟩ := ((stock _).mp zs).2 _ (below_top (at_top V V.empty))
  obtain ⟨b,bk,zb,ub⟩ := ((stock _).mp zs).2 _ (at_top V V.one)
  refine ⟨_,(prod _).mpr ⟨a,b,ak,bk,rfl⟩,⟨a,ak,b,bk,rfl,za,zb⟩,?_⟩
  rintro q _ ⟨x,xk,y,yk,rfl,zx,zy⟩
  rw [ua _ xk zx,ub _ yk zy]

/-- The pullback bank is a genuine map on the full power set.
Its exact read is global, and gives the scoped statement as well. -/
theorem derive_pull_bank {δ H Scope Stock K Dec : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H)
    (inc : V.sub (V.app H δ) Scope)
    (sr : V.mem Stock (V.app H δ)) (kr : V.mem K (V.app H δ))
    (dm : V.Map Dec Stock K) :
    ∃ M, V.mem M (V.app H δ) ∧ V.Map M (V.power K) (V.power Stock) ∧
      ScopedLiteralPullBank V Scope Stock (V.power K) Dec M ∧
      ∀ B, V.sub B K → ∀ z, V.mem z Stock →
        (V.mem z (V.app M B) ↔ V.mem (V.app Dec z) B) := by
  obtain ⟨R,r⟩ := V.relate (V.power K) (V.power Stock) (push Stock (V.env Dec))
    (fun s => ∀ z, V.mem z (s 1) ↔ V.mem z (s 2) ∧
      ∃ y, V.atPair (s 3) z y ∧ V.mem y (s 0)) (by sets16410)
  change V.Rel (V.power K) (V.power Stock) R (fun B C => ∀ z, V.mem z C ↔
    V.mem z Stock ∧ ∃ y, V.atPair Dec z y ∧ V.mem y B) at r
  obtain ⟨M,m,read⟩ := select r (by
    intro B _
    obtain ⟨C,c⟩ := V.cut Stock (push Dec (V.env B))
      (fun s => ∃ y, V.atPair (s 1) (s 0) y ∧ V.mem y (s 2)) (by int16410)
    exact ⟨C,(V.laws.power_spec _ _).mpr (fun _ zc => ((c _).mp zc).1),c⟩)
  have tr := h.trans d.1.1 (at_top _ _)
  have pr := rank_power_mem d h sr
  refine ⟨M,rank_map_mem d h (rank_power_mem d h kr) pr m,m,?_,?_⟩
  · intro B bt
    refine ⟨_,inc _ (tr _ pr _ (m.2 _ bt).1),(m.2 _ bt).2,fun z _ => (read B bt z).trans ?_⟩
    exact ⟨fun ⟨zs,y,dy,yb⟩ =>
      ⟨zs,y,inc _ (tr _ kr _ (pair_domain dm dy).2),dy,yb⟩,
      fun ⟨zs,y,_,dy,yb⟩ => ⟨zs,y,dy,yb⟩⟩
  · intro B bs z zs
    rw [read B ((V.laws.power_spec _ _).mpr bs),and_iff_right zs]
    exact ⟨fun ⟨_,dy,yb⟩ => (map_at dm dy).symm ▸ yb,fun yb => ⟨_,(dm.2 _ zs).2,yb⟩⟩

end IU13B1.RankClock.Rule5
