import IU13BNativeRule5DeriveStock

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}


/-- All internal arities are represented together. The index set is
exact, the graph is total, and every row is the literal restriction
of the j-image of the tested set to the target support stock. -/
structure ActualDerivedTower (V : ZFCModel.{0}) (N L j I E U : V.obj) : Prop where
  keys : ∀ t, V.mem t I ↔ ∃ n B D, V.mem n V.omega ∧ V.atPair N n D ∧
    V.sub B D ∧ t = V.ordered n B
  map : V.Map E I (V.power U)
  read : ∀ n, V.mem n V.omega → ∀ B, V.sub B (V.app N n) → ∀ z,
    V.mem z (V.app E (V.ordered n B)) ↔ V.mem z (V.app L n) ∧ V.mem z (V.app j B)

/-- Construct the index set and the extender from one elementary map,
using only its restriction to the tested sets. -/
theorem derive_tower_graph {δ H X Y j W U N L : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H)
    (e : Elementary V X Y j) (inc : V.sub (V.app H δ) X)
    (wr : V.mem W (V.app H δ)) (ur : V.mem U (V.app H δ))
    (nm : V.Map N V.omega W) (lm : V.Map L V.omega U)
    (nb : ∀ n, V.mem n V.omega → V.sub (V.app N n) W)
    (lb : ∀ n, V.mem n V.omega → V.sub (V.app L n) U) :
    ∃ I E, V.mem I (V.app H δ) ∧ V.mem E (V.app H δ) ∧ ActualDerivedTower V N L j I E U := by
  obtain ⟨P,p⟩ := V.cartesian V.omega (V.power W)
  have pr := limit_rank_product_object d h (rank_omega_mem d h) (rank_power_mem d h wr) p
  obtain ⟨I,k⟩ := V.cut P (push N (V.env V.omega))
    (fun s => ∃ n B D, V.mem n (s 2) ∧ V.atPair (s 1) n D ∧
      V.sub B D ∧ s 0 = V.ordered n B) (by sets16410)
  change ∀ t, V.mem t I ↔ V.mem t P ∧
    ∃ n B D, V.mem n V.omega ∧ V.atPair N n D ∧ V.sub B D ∧ t = V.ordered n B at k
  have ir := rank_subset_mem h pr (show V.sub I P from fun _ ti => ((k _).mp ti).1)
  have keys (t) : V.mem t I ↔ ∃ n B D, V.mem n V.omega ∧ V.atPair N n D ∧
      V.sub B D ∧ t = V.ordered n B := by
    refine ⟨fun ti => ((k _).mp ti).2,fun yes => (k _).mpr ⟨?_,yes⟩⟩
    obtain ⟨n,B,D,nw,nd,bs,eq⟩ := yes
    rw [← map_at nm nd] at bs
    exact (p _).mpr ⟨n,B,nw,(V.laws.power_spec _ _).mpr (fun _ xb => nb _ nw _ (bs _ xb)),eq⟩
  obtain ⟨R,r⟩ := V.relate I (V.power U) (push L (V.env j))
    (fun s => ∃ n B T A, s 0 = V.ordered n B ∧ V.atPair (s 2) n T ∧ V.atPair (s 3) B A ∧
      ∀ z, V.mem z (s 1) ↔ V.mem z T ∧ V.mem z A) (by sets16410)
  change V.Rel I (V.power U) R (fun t C => ∃ n B T A, t = V.ordered n B ∧
    V.atPair L n T ∧ V.atPair j B A ∧ ∀ z, V.mem z C ↔ V.mem z T ∧ V.mem z A) at r
  obtain ⟨E,em,read⟩ := select r (by
    intro t ti
    obtain ⟨n,B,D,nw,nd,bs,eq⟩ := (keys _).mp ti
    rw [← map_at nm nd] at bs
    have bx := inc _ (rank_subset_mem h wr (show V.sub B W from fun _ xb => nb _ nw _ (bs _ xb)))
    obtain ⟨C,c⟩ := V.cut (V.app L n) (V.env (V.app j B))
      (fun s => V.mem (s 0) (s 1)) (by int16410)
    have cu : V.sub C U := fun _ zc => lb _ nw _ ((c _).mp zc).1
    exact ⟨C,(V.laws.power_spec _ _).mpr cu,n,B,_,_,eq,(lm.2 _ nw).2,
      (e.1.2 _ bx).2,c⟩)
  refine ⟨I,E,ir,rank_map_mem d h ir (rank_power_mem d h ur) em,keys,em,?_⟩
  intro n nw B bs z
  obtain ⟨m,B',T,A,eq,mt,ba,c⟩ := read (V.ordered n B)
    ((keys _).mpr ⟨n,B,_,nw,(nm.2 _ nw).2,bs,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  rw [c,map_at lm mt,map_at e.1 ba]

/-- Both source and target stocks are computed in the original model. -/
theorem derive_actual_tower {δ H X Y j τ α : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H)
    (e : Elementary V X Y j) (inc : V.sub (V.app H δ) X)
    (td : V.mem τ δ) (ad : V.mem α δ) :
    ∃ N L W U I E, V.mem N (V.app H δ) ∧ V.mem L (V.app H δ) ∧
      V.mem I (V.app H δ) ∧ V.mem E (V.app H δ) ∧
      V.mem W (V.app H δ) ∧ V.mem U (V.app H δ) ∧
      (∀ n, V.mem n V.omega → V.sub (V.app N n) W) ∧
      V.Map N V.omega W ∧ V.Map L V.omega U ∧
      (∀ n, V.mem n V.omega → SupportStock V n τ (V.app N n)) ∧
      (∀ n, V.mem n V.omega → SupportStock V n α (V.app L n)) ∧
      ActualDerivedTower V N L j I E U := by
  obtain ⟨N,W,nr,wr,nm,nb,ns⟩ := derived_support_roster d h (h.ordinals d.1.1 (at_top _ _) _ td)
  obtain ⟨L,U,lr,ur,lm,lb,ls⟩ := derived_support_roster d h (h.ordinals d.1.1 (at_top _ _) _ ad)
  obtain ⟨I,E,ir,er,t⟩ := derive_tower_graph d h e inc wr ur nm lm nb lb
  exact ⟨N,L,W,U,I,E,nr,lr,ir,er,wr,ur,nb,nm,lm,ns,ls,t⟩

end IU13B1.RankClock.Rule5
