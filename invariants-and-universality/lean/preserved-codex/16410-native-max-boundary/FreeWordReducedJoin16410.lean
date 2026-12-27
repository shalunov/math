import FreeWordFirstPush16410

/-! Exact internal adjacency in a joined word. A reduced left word
and a reduced right word have a reduced join when the original
adjacent signs do not cancel at their boundary. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7200000
set_option maxRecDepth 6500

namespace IU16410.FreeWord
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

theorem reduced_join_no_boundary {S opp n k f l r input : M.obj}
    (hn : M.mem n M.omega) (hk : M.mem k M.omega) (off : NatOffset M n f)
    (L : M.Map l n S) (R : M.Map r k S) (J : JoinedMap M S n k f l r input)
    (left : Reduced M opp l) (right : Reduced M opp r)
    (safe : M.mem M.empty k → ¬CanCancel M opp n l (M.app r M.empty)) :
    Reduced M opp input := by
  intro i j x y adj xi yj bad
  have jTotal := (pair_domain J.map yj).1
  have iTotal := (pair_domain J.map xi).1
  rcases (nat_offset_partition off hk j).mp jTotal with jL|⟨b,bK,jr⟩
  · have ij : M.mem i j := adj.symm ▸ (M.mem_succ _ _).mpr (.inr rfl)
    have iL := M.omega_ord.2.1 _ hn _ jL _ ij
    have leftX := (J.left i iL).symm.trans (map_at J.map xi)
    have leftY := (J.left j jL).symm.trans (map_at J.map yj)
    exact left i j x y adj (leftX ▸ (L.2 _ iL).2) (leftY ▸ (L.2 _ jL).2) bad
  · have be : M.app f b = j := map_at off.map jr
    have bω := M.omega_ord.1 _ hk _ bK
    have hY : M.app r b = y := (J.right _ bK).symm.trans
      ((congrArg (M.app input) be).trans (map_at J.map yj))
    have py : M.atPair r b y := hY ▸ (R.2 _ bK).2
    rcases (nat_offset_partition off hk i).mp iTotal with iL|⟨a,aK,ir⟩
    · have jω : M.mem j M.omega := be ▸ (off.map.2 _ bω).1
      have atBoundary : j = n := by
        rcases M.omega_ord.2.2 _ _ jω hn with e|e|e
        · exact e
        · exact (nat_offset_disjoint off bω (be.symm ▸ e)).elim
        · have nm : M.mem n (M.succ i) := adj ▸ e
          rcases (M.mem_succ _ _).mp nm with before|eq
          · exact (not_self M _ (M.omega_ord.2.1 _ hn _ iL _ before)).elim
          · exact (not_self M _ (eq.symm ▸ iL)).elim
      have B : b = M.empty := nat_offset_injective off b M.empty bω M.laws.infinity.1.1
        ((be.trans atBoundary).trans off.start.symm)
      subst b
      have lx : M.app l i = x := (J.left _ iL).symm.trans (map_at J.map xi)
      exact safe bK ⟨i,x,atBoundary.symm.trans adj,lx ▸ (L.2 _ iL).2,hY.symm ▸ bad⟩
    · have ae : M.app f a = i := map_at off.map ir
      have aω := M.omega_ord.1 _ hk _ aK
      have adj' : b = M.succ a := nat_offset_injective off b (M.succ a) bω
        (M.laws.infinity.1.2 _ aω) (be.trans (adj.trans
          ((congrArg M.succ ae).symm.trans (off.step a aω).symm)))
      have hX : M.app r a = x := (J.right _ aK).symm.trans
        ((congrArg (M.app input) ae).trans (map_at J.map xi))
      exact right a b x y adj' (hX ▸ (R.2 _ aK).2) py bad

end IU16410.FreeWord
