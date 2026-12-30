import SharpActualEMCrossShift
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y i j K O C E S W Q D F T a b d n s t p y : V.obj}
  {H : V.obj → Prop} {G : SharpEMDecoder V}

/-- Membership at the limit cut is witnessed earlier in the same marked
history. If every smaller Y-cut misses the object, Y has a gap below j. -/
theorem SharpEMRealizationTest.cross_isolation (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (jy : V.mem j Y)
    (out : ∀ l, V.mem l Y → V.mem l j → ∀ Z O C E S,
      sharpEMCutFrame V A l Z O C E S → ¬ V.mem y Z)
    (f : sharpEMCutFrame V A j K O C E S) (yk : V.mem y K) :
    ∃ b, V.mem b j ∧ ∀ l, V.mem b l → V.mem l j → ¬ V.mem l Y := by
  obtain ⟨R,hist,last⟩ := sharp_actual_em_order_last f.1.2
  have union : ∃ b X, V.mem b j ∧ V.atPair R b X ∧ V.mem y X := by
    obtain ⟨_,_,rfl,_,rule⟩ := hist
    exact ((rule _ _ last).2 (q.ord jy).2.2.2 _).mp yk
  obtain ⟨b,X,bj,bx,yx⟩ := union
  have ob := ord_mem f.1.1 bj
  obtain ⟨U,_,_,_,_,small⟩ := sharp_actual_em_cut_at A ob
  have eq : U = X := by
    obtain ⟨M,earlier,mu⟩ := sharp_actual_em_order_last small.1.2
    have same := relative_history_coherent ob f.1.1 (fun Z P Q l r => by
      obtain ⟨_,_,one⟩ := sharp_marked_def_base_exists_unique V A Z
      exact (one P l).trans (one Q r).symm) earlier hist b
      ((V.mem_succ _ _).mpr (.inr rfl)) ((V.mem_succ _ _).mpr (.inl bj))
    obtain ⟨_,_,rfl,mm,_⟩ := earlier
    obtain ⟨_,_,rfl,rm,_⟩ := hist
    exact (map_at mm mu).symm.trans (same.trans (map_at rm bx))
  subst X
  refine ⟨b,bj,?_⟩
  intro l bl lj ly
  obtain ⟨_,_,_,_,_,g⟩ := sharp_actual_em_cut_at A (q.ord ly).1
  exact out l ly lj _ _ _ _ _ g (sharp_actual_em_cut_sub small g bl _ yx)

/-- A failed membership guard must observe a moving name. Transitivity
excludes every fixed object of the cut, including the marked parameter. -/
theorem sharpEMCrossEscape.guard
    (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (cut : sharpEMCutFrame V A v W Q D F T)
    (f : sharpEMCutFrame V A i K O C E S)
    (iy : V.mem i Y) (lt : sharpEMFrameLater V W (fun x => V.mem x Y) i n t)
    (escape : sharpEMCrossEscape G W K Q T n s t p d a b y)
    (guard : sharpEMGuarded G d) :
    V.Ordinal y ∧ ∃ r h, V.mem r V.omega ∧ V.mem h n ∧
      V.app b r = V.app t h ∧ V.mem y (V.app t h) := by
  obtain ⟨l,r,z,lc,rc,zw,dl,dr,ml,mr⟩ := guard
  obtain ⟨tr,ak,_⟩ := sharp_actual_em_history_mark q.facts.mark f.1.1 (q.ord iy).2.1
    (sharp_actual_em_order_last f.1.2)
  have ym : ¬ V.mem y A := fun ya => escape.outside.1 (tr _ ak _ ya)
  have hit := (sharp_actual_em_fresh_guard G cut escape.pair.2.1 escape.body escape.least
    escape.fresh ym _ _ lc rc dl dr).2.2 _ zw ml mr
  rcases escape.pair.2.2 _ zw with ⟨eq,fx⟩|⟨h,hn,_,e⟩
  · exact (escape.outside.1 (tr _ (eq ▸ fx) _ hit)).elim
  have yh : V.mem y (V.app t h) := e.symm ▸ hit
  exact ⟨ord_mem (q.ord (lt.2.1 _ hn).1).1 yh,z,h,zw,hn,e.symm,yh⟩

end IU13B2.Dyadic.InternalTree.Loom
