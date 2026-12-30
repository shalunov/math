import SharpActualEMFirstDepth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A i j K O C E S W Q D F T : V.obj}

/-- Any nonempty internal prefix sufficient for the failure must contain
an entry outside U if all assignments into U return to K. -/
theorem sharp_actual_em_new_entry_at (G : SharpEMDecoder V) {U p d a y n : V.obj}
    (uw : V.sub U W) (rows : sharpEMDepthRows G U K W Q T)
    (pc : V.mem p G.C) (dc : V.mem d G.C) (pd : V.atPair G.Bdy p d)
    (am : V.Map a V.omega W) (out : ¬ V.mem y K)
    (nw : V.mem n V.omega) (zero : V.mem V.empty n)
    (read : ∀ r, V.Map r V.omega W → (∀ h, V.mem h n → V.app a h = V.app r h) →
      sharpEMLeastFailure V W Q T d r y) :
    ∃ h, V.mem h n ∧ ¬ V.mem (V.app a h) U := by
  apply Classical.byContradiction
  intro none
  have old (h) (hn : V.mem h n) : V.mem (V.app a h) U :=
    Classical.byContradiction fun no => none ⟨h,hn,no⟩
  let x := V.app a V.empty
  obtain ⟨R,rel⟩ := V.relate V.omega U (push n (push a (V.env x)))
    (fun s => (V.mem (s 0) (s 2) → V.atPair (s 3) (s 0) (s 1)) ∧
      (¬ V.mem (s 0) (s 2) → s 1 = s 4)) (by int16410)
  change V.Rel V.omega U R (fun h v => (V.mem h n → V.atPair a h v) ∧
    (¬ V.mem h n → v = x)) at rel
  obtain ⟨r,rm,pad⟩ := select rel (fun h hw => by
    by_cases hn : V.mem h n
    · exact ⟨_,old h hn,fun _ => (am.2 _ hw).2,fun no => (no hn).elim⟩
    · exact ⟨x,old _ zero,fun pos => (hn pos).elim,fun _ => rfl⟩)
  have same (h) (hn : V.mem h n) := map_at am ((pad h (V.omega_ord.1 _ nw _ hn)).1 hn)
  exact out (rows _ _ _ _ pc dc pd rm (read r (sharp_em_map_widen rm uw) same))

/-- The reading bound is chosen from the body alone, before the frame,
assignment or earlier level. If the bound is zero include a default slot
so that padding still works when the earlier level is empty. -/
theorem sharp_actual_em_new_entry_prefix (G : SharpEMDecoder V) {d : V.obj}
    (dc : V.mem d G.C) :
    ∃ n, V.mem n V.omega ∧ V.mem V.empty n ∧
      (∀ A j W Q D F T a r, sharpEMCutFrame V A j W Q D F T →
        V.Map a V.omega W → V.Map r V.omega W →
        (∀ h, V.mem h n → V.app a h = V.app r h) →
        ∀ y, sharpEMLeastFailure V W Q T d a y ↔ sharpEMLeastFailure V W Q T d r y) ∧
      ∀ A j W Q D F T U K p a y, sharpEMCutFrame V A j W Q D F T →
        V.sub U W → sharpEMDepthRows G U K W Q T →
        V.mem p G.C → V.atPair G.Bdy p d → V.Map a V.omega W →
        sharpEMLeastFailure V W Q T d a y → ¬ V.mem y K →
        ∃ h, V.mem h n ∧ ¬ V.mem (V.app a h) U := by
  obtain ⟨m,mw,base⟩ := sharp_actual_em_failure_prefix G dc
  obtain ⟨n,nw,zero,mn⟩ : ∃ n, V.mem n V.omega ∧ V.mem V.empty n ∧ V.sub m n := by
    rcases V.omega_ord.2.2 _ _ V.laws.infinity.1.1 mw with e|em|me
    · exact ⟨_,V.laws.infinity.1.2 _ mw,(V.mem_succ _ _).mpr (.inr e),
        fun _ hm => (V.mem_succ _ _).mpr (.inl hm)⟩
    · exact ⟨_,mw,em,fun _ hm => hm⟩
    · exact (V.laws.empty_spec _ me).elim
  refine ⟨n,nw,zero,?_,?_⟩
  · intro A j W Q D F T a r g am rm same
    exact base _ _ _ _ _ _ _ _ _ g am rm (fun h hm => same h (mn h hm))
  · intro A j W Q D F T U K p a y g uw rows pc pd am fail out
    apply sharp_actual_em_new_entry_at G uw rows pc dc pd am out nw zero
    intro r rm same
    exact (base _ _ _ _ _ _ _ _ _ g am rm (fun h hm => same h (mn h hm)) y).mp fail

/-- At the first bad level a least failure escapes K using at least one
new parameter from the successor stage. -/
theorem sharp_actual_em_new_entry (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (ij : V.mem i j) (lim : ¬ ∃ z, V.mem z i ∧ i = V.succ z)
    (bad : ¬ sharpEMNegativeClosed G K W Q T) :
    ∃ c b X U p d a y, V.mem b i ∧ V.mem c b ∧ b = V.succ c ∧
      relativeLast V (sharpMarkedDefBase V A) b X ∧
      relativeLast V (sharpMarkedDefBase V A) c U ∧
      (∀ z Y, V.mem z b → relativeLast V (sharpMarkedDefBase V A) z Y →
        sharpEMDepthRows G Y K W Q T) ∧
      V.mem p G.C ∧ V.mem d G.C ∧ V.atPair G.Bdy p d ∧ V.Map a V.omega X ∧
      sharpEMLeastFailure V W Q T d a y ∧ ¬ V.mem y K ∧
      ∃ h, V.mem h V.omega ∧ ¬ V.mem (V.app a h) U := by
  obtain ⟨c,b,X,bi,cb,e,lx,no,earlier⟩ := sharp_actual_em_first_depth G f g ij lim bad
  have ob := ord_mem f.1.1 bi
  have oc := ord_mem ob cb
  obtain ⟨U,_,_,_,_,u⟩ := sharp_actual_em_cut_at A oc
  have lu := sharp_actual_em_order_last u.1.2
  have bj := g.1.1.1 _ ij _ bi
  have uw := sharp_actual_em_cut_sub u g (g.1.1.1 _ bj _ cb)
  have xw := (sharp_actual_em_canonical_initial g.1.1 g.1.2 ob (.inr bj) lx).1
  apply Classical.byContradiction
  intro none
  apply no
  intro p d a y pc dc pd am fail
  apply Classical.byContradiction
  intro out
  obtain ⟨n,nw,_,_,hit⟩ := sharp_actual_em_new_entry_prefix G dc
  obtain ⟨h,hn,new⟩ := hit _ _ _ _ _ _ _ _ _ _ _ _ g uw (earlier c U cb lu) pc pd
    (sharp_em_map_widen am xw) fail out
  exact none ⟨c,b,X,U,p,d,a,y,bi,cb,e,lx,lu,earlier,pc,dc,pd,am,fail,out,
    h,V.omega_ord.1 _ nw _ hn,new⟩

end IU13B2.Dyadic.InternalTree.Loom
