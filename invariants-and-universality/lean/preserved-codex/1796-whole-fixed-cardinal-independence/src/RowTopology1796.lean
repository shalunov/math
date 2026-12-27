import UniformBlocks1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {T U P W t d x : M.obj} {G D : GroupCode M}

theorem row_interior (l : Blocks M T U P W) (g : PowerAlgebra G D W)
    (o : RowOpen M D.carrier T U t) (hx : M.mem x D.carrier) (hd : M.mem d M.omega) :
    ∃ V, M.mem V t ∧ M.mem x V ∧ ∀ y, M.mem y V → NearRows M T U d x y := by
  obtain ⟨V,h⟩ := M.cut D.carrier (push D.carrier (push M.omega (push M.K
    (push T (push U (push d (M.env x)))))))
    (fun s => ∃ b, M.mem b (s 2) ∧ ∀ y, M.mem y (s 1) →
      Close M (s 2) (s 3) (s 4) (s 5) b (s 0) y →
      Close M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) y)
    (by apply ZFCModel.D.some; apply ZFCModel.D.both; apply ZFCModel.D.atom; apply ZFCModel.D.every; apply ZFCModel.D.imp; apply ZFCModel.D.atom;
        apply ZFCModel.D.imp; apply dClose; apply dClose)
  change ∀ z, M.mem z V ↔ M.mem z D.carrier ∧ ∃ b, M.mem b M.omega ∧
    ∀ y, M.mem y D.carrier → NearRows M T U b z y → NearRows M T U d x y at h
  refine ⟨V,(o _).mpr ⟨fun _ e => ((h _).mp e).1,?_⟩,
    (h _).mpr ⟨hx,d,hd,fun _ _ e => e⟩,?_⟩
  · intro z hz
    obtain ⟨a,b,hb,u⟩ := (h _).mp hz
    obtain ⟨c,hc,w⟩ := double_room hb
    refine ⟨c,hc,fun y hy k => (h _).mpr ⟨hy,c,hc,?_⟩⟩
    exact fun _ hr v => u _ hr (block_triangle l g w a hy hr k v)
  intro y hy
  obtain ⟨a,_,_,u⟩ := (h _).mp hy
  exact u _ a (near_same (g.map _ a))

theorem nat_upper {i j : M.obj} (hi : M.mem i M.omega) (hj : M.mem j M.omega) :
    ∃ k, M.mem k M.omega ∧ M.sub i k ∧ M.sub j k := by
  rcases M.omega_ord.2.2 _ _ hi hj with rfl|a|a
  · exact ⟨_,hi,fun _ h => h,fun _ h => h⟩
  · exact ⟨_,hj,M.omega_ord.2.1 _ hj _ a,fun _ h => h⟩
  exact ⟨_,hi,fun _ h => h,M.omega_ord.2.1 _ hi _ a⟩

theorem row_group_topology (l : Blocks M T U P W) (g : PowerAlgebra G D W)
    (o : RowOpen M D.carrier T U t) : GroupTopology D t := by
  have sub {V} (h : M.mem V t) := ((o _).mp h).1
  refine ⟨fun _ u => sub u,(o _).mpr ⟨fun _ e => (M.laws.empty_spec _ e).elim,
    fun _ e => (M.laws.empty_spec _ e).elim⟩,
    (o _).mpr ⟨fun _ e => e,fun _ _ => ⟨_,M.laws.infinity.1.1,fun _ a _ => a⟩⟩,?_,?_,?_,?_⟩
  · intro F s
    apply (o _).mpr
    constructor
    · intro x hx
      obtain ⟨_,v,e⟩ := (M.laws.union_spec _ _).mp hx
      exact sub (s _ v) _ e
    intro x hx
    obtain ⟨V,v,e⟩ := (M.laws.union_spec _ _).mp hx
    obtain ⟨i,hi,p⟩ := ((o _).mp (s _ v)).2 _ e
    exact ⟨_,hi,fun _ a b => (M.laws.union_spec _ _).mpr ⟨_,v,p _ a b⟩⟩
  · intro A B C a b h
    refine (o _).mpr ⟨fun _ e => sub a _ ((h _).mp e).1,?_⟩
    intro x hx
    obtain ⟨i,hi,p⟩ := ((o _).mp a).2 _ ((h _).mp hx).1
    obtain ⟨j,hj,q⟩ := ((o _).mp b).2 _ ((h _).mp hx).2
    obtain ⟨k,hk,s,z⟩ := nat_upper hi hj
    exact ⟨_,hk,fun _ e f => (h _).mpr ⟨p _ e (near_weaken f s),q _ e (near_weaken f z)⟩⟩
  · intro x y hx hy V v z
    obtain ⟨i,hi,p⟩ := ((o _).mp v).2 _ z
    obtain ⟨b,hb,w⟩ := double_room hi
    obtain ⟨A,a,u,r⟩ := row_interior l g o hx hb
    obtain ⟨B,c,f,s⟩ := row_interior l g o hy hb
    refine ⟨_,_,a,c,u,f,?_⟩
    intro x' y' h k
    have t := sub a _ h
    have j := sub c _ k
    exact p _ (group_product (H := D) t j) (block_product l g w hx t hy j (r _ h) (s _ k))
  intro x hx V v z
  obtain ⟨i,hi,p⟩ := ((o _).mp v).2 _ z
  obtain ⟨b,hb,w⟩ := double_room hi
  obtain ⟨A,a,u,r⟩ := row_interior l g o hx hb
  exact ⟨_,a,u,fun _ e => p _ (D.unary.2 _ (sub a _ e)).1
    (block_inverse l g w hx (sub a _ e) (r _ e))⟩

end IU1796.Lower
