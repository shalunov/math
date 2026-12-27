import DouchaSimpleRowPlan16410

/-! Legality and noninterference of each actual directed base-row
action. An earlier right action cannot be the left neighbor of a
later left action: its later exterior would also direct that row right. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 47000000
set_option maxRecDepth 16000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

structure SimpleAdjacent (M : ZFCModel.{0})
    (n flags N depth paths lo hi rights active row node a b p : M.obj) : Prop where
  nodeIn : M.mem node N
  component : ResidualComponent M n (NodeResidue M N depth paths lo hi node) a b
  here : M.mem p b ∧ ¬M.mem p a
  after : M.mem (M.succ p) b ∧ ¬M.mem (M.succ p) a
  chosen : (M.mem row rights ∧ row = p) ∨ (¬M.mem row rights ∧ row = M.succ p)
  avoidsEarlier : ∀ j, M.mem j active → BeforeAction M rights j row → j ≠ p ∧ j ≠ M.succ p

theorem simple_action_has_adjacent {U : GroupCode M}
    {B n q N space parent depth paths lo hi val flags active rights count ranks row : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (marked : ∀ t, M.mem t N → ∀ a b,
      ResidualComponent M n (NodeResidue M N depth paths lo hi t) a b →
        ∃ s, M.mem s b ∧ ¬M.mem s a ∧ M.app flags s ≠ M.empty)
    (P : SimpleRowPlan M n flags N depth paths lo hi active rights count ranks)
    (hrow : M.mem row active) :
    ∃ t a b p, SimpleAdjacent M n flags N depth paths lo hi rights active row t a b p := by
  classical
  obtain ⟨rn,zero⟩ := (P.actions row).mp hrow
  have rw' := M.omega_ord.1 _ hn _ rn
  have adj : ∃ t a b p, M.mem t N ∧
      ResidualComponent M n (NodeResidue M N depth paths lo hi t) a b ∧
      (M.mem p b ∧ ¬M.mem p a) ∧ (M.mem (M.succ p) b ∧ ¬M.mem (M.succ p) a) ∧
      ((M.mem row rights ∧ row = p) ∨ (¬M.mem row rights ∧ row = M.succ p)) := by
    by_cases direction : M.mem row rights
    · obtain ⟨t,a,b,s,tn,C,rb,ra,sb,_,rs,_⟩ := ((P.rightActions row).mp direction).2
      have bw := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ C.hiBound
      have js := collapse_succ_le (M.omega_ord.1 _ bw _ sb) rs
      have jb := js.elim (fun e => e.symm ▸ sb) (fun h => M.omega_ord.2.1 _ bw _ sb _ h)
      have aw := M.omega_ord.1 _ hn _ C.loBound
      have ja : ¬M.mem (M.succ row) a := fun h =>
        ra (M.omega_ord.2.1 _ aw _ h _ ((M.mem_succ _ _).mpr (.inr rfl)))
      exact ⟨t,a,b,row,tn,C,⟨rb,ra⟩,⟨jb,ja⟩,.inl ⟨direction,rfl⟩⟩
    · obtain ⟨t,tn,res,_⟩ := unique_residue_of_row T G rn
      obtain ⟨a,b,C,rb,ra⟩ := residue_component_of_row hn T tn res
      obtain ⟨s,sb,sa,ext⟩ := marked t tn a b C
      have bw := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ C.hiBound
      have sw := M.omega_ord.1 _ bw _ sb
      have sr : M.mem s row := by
        rcases M.omega_ord.2.2 _ _ sw rw' with eq|lt|gt
        · exact (ext (eq.symm ▸ zero)).elim
        · exact lt
        · exact (direction ((P.rightActions row).mpr ⟨hrow,t,a,b,s,tn,C,rb,ra,sb,sa,gt,ext⟩)).elim
      obtain ⟨p,_,eq⟩ := (M.pred row rw').resolve_left (nonempty_set sr)
      have pr : M.mem p row := eq.symm ▸ (M.mem_succ _ _).mpr (.inr rfl)
      have pb := M.omega_ord.2.1 _ bw _ rb _ pr
      have pa : ¬M.mem p a := by
        intro pa
        rcases (M.mem_succ _ _).mp (eq ▸ sr) with sp|sp
        · exact sa (M.omega_ord.2.1 _ (M.omega_ord.1 _ hn _ C.loBound) _ pa _ sp)
        · exact sa (sp.symm ▸ pa)
      exact ⟨t,a,b,p,tn,C,⟨pb,pa⟩,⟨eq ▸ rb,fun h => ra (eq.symm ▸ h)⟩,.inr ⟨direction,eq⟩⟩
  obtain ⟨t,a,b,p,tn,C,rp,rj,dir⟩ := adj
  refine ⟨t,a,b,p,⟨tn,C,rp,rj,dir,?_⟩⟩
  intro j hja earlier
  rcases dir with ⟨right,atP⟩|⟨left,atJ⟩
  · subst row
    rcases earlier with ⟨_,nr|jp⟩|⟨_,nr,_⟩
    · exact (nr right).elim
    · have pw := M.omega_ord.1 _ hn _ rn
      exact ⟨fun e => not_self M _ (e ▸ jp),fun e =>
        not_self M _ (M.omega_ord.2.1 _ pw _ (e ▸ jp) _
          ((M.mem_succ _ _).mpr (.inr rfl)))⟩
    · exact (nr right).elim
  · rcases earlier with ⟨jright,_⟩|⟨_,_,rjlt⟩
    · refine ⟨?_,fun e => left (e ▸ jright |> (fun h => atJ.symm ▸ h))⟩
      intro eq
      subst j
      obtain ⟨s,c,d,w,sn,D,pd,pc,wd,wc,pw,ext⟩ := ((P.rightActions p).mp jright).2
      obtain ⟨node,low,high⟩ := residue_rosters_unique hn T G tn sn C D rp.1 rp.2 pd pc
      subst s c d
      have ww := M.omega_ord.1 _ (M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ C.hiBound) _ wd
      rcases collapse_succ_le ww pw with eq|lt
      · exact ext ((atJ.trans eq) ▸ zero)
      · exact left ((P.rightActions row).mpr ⟨hrow,t,a,b,w,tn,C,atJ.symm ▸ rj.1,
          (fun h => rj.2 (atJ ▸ h)),wd,wc,atJ.symm ▸ lt,ext⟩)
    · have jw := M.omega_ord.1 _ hn _ ((P.actions j).mp hja).1
      exact ⟨fun e => not_self M _ (M.omega_ord.2.1 _ jw _ rjlt _
        (atJ.symm ▸ (M.mem_succ _ _).mpr (.inr e))),
        fun e => not_self M _ ((atJ.trans e.symm) ▸ rjlt)⟩

end IU16410.DouchaMixed
