import DouchaResidueComponents16410

/-! Distinct actual maximal residue intervals cannot share a row,
and the laminar parent relation gives every row a unique residue. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 43000000
set_option maxRecDepth 14000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem unique_residue_of_row {U : GroupCode M}
    {B n q N space parent depth paths lo hi val i : M.obj}
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi) (ih : M.mem i n) :
    ∃ t, M.mem t N ∧ NodeResidue M N depth paths lo hi t i ∧
      ∀ s, M.mem s N → NodeResidue M N depth paths lo hi s i → s = t := by
  obtain ⟨t,tn,ih,maximum⟩ := greatest_container U T ih
  have res : NodeResidue M N depth paths lo hi t i :=
    ⟨ih,fun s sn st si => maximum s sn si (ancestor_index_lt T.parentCode sn st)⟩
  refine ⟨t,tn,res,?_⟩
  intro s sn sr
  rcases G.laminar s t i sn tn sr.1 res.1 with eq|st|ts
  · exact eq
  · exact (res.2 s sn st sr.1).elim
  · exact (sr.2 t tn ts res.1).elim

theorem residue_components_eq {n a b c d i : M.obj} {R : M.obj → Prop}
    (hn : M.mem n M.omega)
    (L : ResidualComponent M n R a b) (R' : ResidualComponent M n R c d)
    (li : M.mem i b) (lia : ¬M.mem i a) (ri : M.mem i d) (ric : ¬M.mem i c) :
    a = c ∧ b = d := by
  have hi := M.laws.infinity.1.2 n hn
  have aw := M.omega_ord.1 _ hn _ L.loBound
  have cw := M.omega_ord.1 _ hn _ R'.loBound
  have bw := M.omega_ord.1 _ hi _ L.hiBound
  have dw := M.omega_ord.1 _ hi _ R'.hiBound
  have iw := M.omega_ord.1 _ bw _ li
  have noLeft
      {a b c : M.obj} (cw : M.mem c M.omega) (bw : M.mem b M.omega)
      (L : ResidualComponent M n R a b) (bad : ∀ j, c = M.succ j → ¬R j)
      (li : M.mem i b) (ric : ¬M.mem i c) (ac : M.mem a c) : False := by
    obtain ⟨p,pw,eq⟩ := (M.pred c cw).resolve_left (nonempty_set ac)
    have pc : M.mem p c := eq.symm ▸ (M.mem_succ _ _).mpr (.inr rfl)
    have pb : M.mem p b := by
      rcases M.omega_ord.2.2 _ _ cw iw with e|ct|tc
      · exact M.omega_ord.2.1 _ bw _ (e.symm ▸ li) _ pc
      · exact M.omega_ord.2.1 _ bw _ li _ (M.omega_ord.2.1 _ iw _ ct _ pc)
      · exact (ric tc).elim
    have pa : ¬M.mem p a := by
      intro q
      rcases (M.mem_succ _ _).mp (eq ▸ ac) with ap|ap
      · exact not_self M _ (M.omega_ord.2.1 _ pw _ ap _ q)
      · exact not_self M _ (ap ▸ q)
    exact bad p eq (L.every p pb pa)
  have noRight
      {b c d : M.obj} (cw : M.mem c M.omega)
      (R' : ResidualComponent M n R c d) (bad : ¬R b)
      (li : M.mem i b) (ric : ¬M.mem i c) (bd : M.mem b d) : False :=
    bad (R'.every b bd (fun bc => ric (M.omega_ord.2.1 _ cw _ bc _ li)))
  refine ⟨?_,?_⟩
  · rcases M.omega_ord.2.2 _ _ aw cw with eq|lt|gt
    · exact eq
    · exact (noLeft cw bw L R'.before li ric lt).elim
    · exact (noLeft aw dw R' L.before ri lia gt).elim
  · rcases M.omega_ord.2.2 _ _ bw dw with eq|lt|gt
    · exact eq
    · exact (noRight cw R' L.after li ric lt).elim
    · exact (noRight aw L R'.after ri lia gt).elim

/-- Component and node witnesses used in any two action tests agree
whenever the intervals actually share a row. -/
theorem residue_rosters_unique {U : GroupCode M}
    {B n q N space parent depth paths lo hi val t s a b c d i : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (tn : M.mem t N) (sn : M.mem s N)
    (L : ResidualComponent M n (NodeResidue M N depth paths lo hi t) a b)
    (R : ResidualComponent M n (NodeResidue M N depth paths lo hi s) c d)
    (li : M.mem i b) (lia : ¬M.mem i a) (ri : M.mem i d) (ric : ¬M.mem i c) :
    t = s ∧ a = c ∧ b = d := by
  obtain ⟨u,_,_,unique⟩ := unique_residue_of_row T G (collapse_cut_below hn L.hiBound li)
  have te := (unique t tn (L.every i li lia)).trans (unique s sn (R.every i ri ric)).symm
  subst s
  exact ⟨rfl,residue_components_eq hn L R li lia ri ric⟩

end IU16410.DouchaMixed
