import IU13BNativeRule5RangeRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 38000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- Compose the genuine evaluations with their transitive collapse.
The codomain, the new graph and all constant representatives are in scope. -/
theorem QuotientValues.collapse {δ H U τ α A E j P Z c G T : V.obj}
    (qv : QuotientValues V U τ α A E j P Z c)
    (cmp : QuotientComparison V U τ E P c)
    (d : Inaccessible V δ) (h : levels V δ H) (incl : V.sub (V.app H δ) U)
    (pr : V.mem P (V.app H δ)) (e : RangeIso V Z T G) :
    ∃ C, V.mem T (V.app H δ) ∧ V.mem C (V.app H δ) ∧ V.mem T U ∧ V.mem C U ∧
      Scope.Collapse V U V.empty V.one V.two τ A α E P T C ∧
      (∀ p, V.mem p P → V.app C p = V.app G (V.app c p)) ∧
      (∀ x y, Scope.ConstantValue V U τ P c x y →
        Scope.ConstantValue V U τ P C x (V.app G y)) ∧
      (∀ x, V.mem x A → ∀ y, Scope.ConstantValue V U τ P C x y ↔ y = V.app G (V.app j x)) := by
  obtain ⟨C,m,read⟩ := push_map qv.map e.map
  have onto : V.Onto C P T := by
    intro y yt
    obtain ⟨z,zz,rfl⟩ := e.onto _ yt
    obtain ⟨p,pp,rfl⟩ := qv.onto _ zz
    exact ⟨_,pp,read _ pp⟩
  have tr := transitive_image_rank d h pr m onto e.trans
  have cr := rank_map_mem d h pr tr m
  have lift (x y) (v : Scope.ConstantValue V U τ P c x y) :
      Scope.ConstantValue V U τ P C x (V.app G y) := by
    obtain ⟨f,fu,a,au,p,pp,eq,k,py⟩ := v
    refine ⟨_,fu,_,au,_,pp,eq,k,?_⟩
    rw [← map_at qv.map py,← read p pp]
    exact (m.2 _ pp).2
  refine ⟨C,tr,cr,incl _ tr,incl _ cr,?_,read,lift,?_⟩
  · refine ⟨fun _ _ => qv.stock _,m,?_,e.trans,?_⟩
    · intro y yt
      obtain ⟨p,pp,rfl⟩ := onto _ yt
      exact ⟨_,pp,(m.2 _ pp).2⟩
    · intro p pp q qp x _ y _ px qy
      have pz := qv.map.2 _ pp
      have qz := qv.map.2 _ qp
      obtain ⟨eq,mem⟩ := cmp _ pp _ qp _ _ pz.2 qz.2
      rw [← map_at m px,← map_at m qy,read p pp,read q qp]
      exact ⟨(show V.app G (V.app c p) = V.app G (V.app c q) ↔ V.app c p = V.app c q from
        ⟨e.inj _ _ pz.1 qz.1,congrArg (V.app G)⟩).trans eq,
        (e.mem _ _ pz.1 qz.1).trans mem⟩
  · intro x xa y
    constructor
    · rintro ⟨f,fu,a,au,p,pp,eq,k,py⟩
      have val := (qv.constants x xa _).mp ⟨_,fu,_,au,_,pp,eq,k,(qv.map.2 _ pp).2⟩
      rw [← map_at m py,read p pp,val]
    · rintro rfl
      exact lift _ _ ((qv.constants x xa _).mpr rfl)

end IU13B1.RankClock.Rule5
