import SharpActualEMInnerSlice
import SharpActualEMNamedParameters
import SharpActualEMInnerLimits
import SharpActualEMClassSlotsSubstitution
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A K i j b β γ : V.obj} {v : Nat → V.obj} {J : V.obj → Prop}

def sharpEMInnerPairTest := sharpEMInnerPairFormula sharpEMLevelSyntax sharpEMInnerTruthSyntax

/-- The internal formula over L[A] recognizes precisely equality of
the ambient slices in the literal parser. -/
theorem sharp_actual_em_inner_pair (G : SharpEMGrammarAt V A v K)
    (vc : ∀ n, sharpLiteralConstructible V A (v n)) (kc : sharpLiteralConstructible V A K)
    (oj : V.Ordinal j) (ij : V.mem i j) (bi : V.mem b i) :
    sharpClassSat V.mem (sharpLiteralConstructible V A) (push b (push i (push j v)))
      sharpEMInnerPairTest ↔ sharpEMPairTest V A b i j := by
  have oi := ord_mem oj ij
  have ob := ord_mem oi bi
  have z := sharp_actual_em_inner_zf V A
  obtain ⟨X,_,_,_,_,l⟩ := sharp_actual_em_cut_at A ob
  obtain ⟨U,_,_,_,_,f⟩ := sharp_actual_em_cut_at A oi
  obtain ⟨W,_,_,_,_,g⟩ := sharp_actual_em_cut_at A oj
  have lx := sharp_actual_em_order_last l.1.2
  have lu := sharp_actual_em_order_last f.1.2
  have lw := sharp_actual_em_order_last g.1.2
  have xc := sharp_marked_stage_is_member ob lx
  have uc := sharp_marked_stage_is_member oi lu
  have wc := sharp_marked_stage_is_member oj lw
  have xu := sharp_actual_em_cut_sub l f bi
  have xw := sharp_actual_em_cut_sub l g (oj.1 _ ij _ bi)
  have ne {a Y : V.obj} (oa : V.Ordinal a) (ba : V.mem b a)
      (level : relativeLast V (sharpMarkedDefBase V A) a Y) : Y ≠ V.empty := by
    obtain ⟨H,h,y⟩ := level
    have s := sharp_actual_em_history_stages oa h _ ((V.mem_succ _ _).mpr (.inr rfl)) _ y
    exact nonempty_set ((s.2.2 _ ob).mpr ba)
  have eq := (sharp_actual_em_inner_slice G vc kc uc wc xc xu xw
    (ne oi bi lu) (ne oj (oj.1 _ ij _ bi) lw) f.2 g.2).trans
      (sharp_actual_em_slice_iff f g xu xw).symm
  have read := fun {a Y} (oa : V.Ordinal a) (yc : sharpLiteralConstructible V A Y) =>
    sharp_actual_em_inner_level G vc kc oa yc
  have same {a R Y : V.obj} (oa : V.Ordinal a)
      (r : relativeLast V (sharpMarkedDefBase V A) a R)
      (y : relativeLast V (sharpMarkedDefBase V A) a Y) : R = Y := by
    obtain ⟨_,h,t⟩ := r
    obtain ⟨_,h',t'⟩ := y
    exact sharp_marked_histories_overlap oa oa h h' _ _ _ t t'
  unfold sharpEMInnerPairTest
  rw [sharp_actual_em_inner_pair_syntax z v vc G.omega (z.ordinals _ ob) (z.ordinals _ oi)
    (z.ordinals _ oj)]
  constructor
  · rintro ⟨x,u,w,cx,cu,cw,hx,hu,hw,ag⟩
    have ex := same ob ((read ob cx).mp hx) lx
    have eu := same oi ((read oi cu).mp hu) lu
    have ew := same oj ((read oj cw).mp hw) lw
    subst x u w
    obtain ⟨_,a,d⟩ := eq.mp ag
    exact ⟨_,_,_,_,_,_,l,a,d⟩
  · rintro ⟨_,_,_,_,_,d,h,p,q⟩
    obtain ⟨rfl,_,_,_,_⟩ := sharp_actual_em_cut_unique h l
    exact ⟨_,_,_,xc,uc,wc,(read ob xc).mpr lx,(read oi uc).mpr lu,(read oj wc).mpr lw,
      eq.mpr ⟨d,p,q⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
