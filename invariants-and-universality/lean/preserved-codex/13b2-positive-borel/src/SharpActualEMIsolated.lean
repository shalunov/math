import SharpActualEMPersistent
import SharpActualEMSilverDepth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v I Z Y σ τ L M : V.obj} {G : SharpEMDecoder V}
variable {H : V.obj → Prop} {i j X W Q D F T U O C E S p d a : V.obj}

/-- A residual test on the actual low set. Only assignments using a
new parameter and bodies outside the settled fragments are needed.
A higher evaluation cap can be chosen separately for every challenged
assignment and proposed escaping value. -/
def sharpEMIsolatedReturns (G : SharpEMDecoder V) (A Y : V.obj) (H : V.obj → Prop) :=
  ∀ i, V.mem i Y → ¬ sharpEMAdherent V H i →
    ∀ c, V.mem (V.succ c) i →
    (∀ t, V.mem (V.succ c) t → V.mem t i → ¬ V.mem t Y ∧ ¬ sharpEMAdherent V H t) →
    ∀ U X B, relativeLast V (sharpMarkedDefBase V A) i U →
      relativeLast V (sharpMarkedDefBase V A) (V.succ c) X →
      relativeLast V (sharpMarkedDefBase V A) c B →
    ∀ p d a y, V.mem p G.C → V.mem d G.C → V.atPair G.Bdy p d →
      ¬ sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy d → ¬ sharpEMGuarded G d →
      V.Map a V.omega X → (∃ h, V.mem h V.omega ∧ ¬ V.mem (V.app a h) B) →
      ¬ V.mem y U → ∃ t W Q D F T, sharpEMAdherent V H t ∧ V.mem i t ∧
        sharpEMCutFrame V A t W Q D F T ∧ ¬ sharpEMLeastFailure V W Q T d a y

/-- This is a characterization of the remaining obligation. It does
not assert that all isolated word points pass the test. -/
theorem SharpEMBoundedTest.isolated (test : SharpEMBoundedTest G A γ k v I Z)
    (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ)
    (hv : sharpEMAdherent V H v)
    (ord : ∀ i, V.mem i Y → V.mem i k ∧ V.mem γ i ∧ ¬ ∃ z, V.mem z i ∧ i = V.succ z) :
    V.sub Y I ↔ sharpEMIsolatedReturns G A Y H := by
  constructor
  · intro sub i iy _ c ci _ U X B lu lx _ p d a y pc dc pd _ _ am _ esc
    obtain ⟨ik,gi,lim⟩ := ord i iy
    have oi := ord_mem test.bound.ord ik
    obtain ⟨_,_,_,_,f,_⟩ := sharp_actual_em_cut_frame oi lu
    obtain ⟨_,_,_,_,_,_,g,_⟩ := test.data
    have cl := (test.return_at ik gi lim f g).mp (sub _ iy)
    have xu := (sharp_actual_em_canonical_initial oi f.1.2 (ord_mem oi ci) (.inr ci) lx).1
    exact ⟨_,_,_,_,_,_,hv,g.1.1.1 _ test.above _ ik,g,
      fun fail => esc (cl _ _ _ _ pc dc pd (sharp_em_map_widen am xu) fail)⟩
  intro small
  obtain ⟨N,cut⟩ := V.cut Y (V.env I) (fun s => ¬ V.mem (s 0) (s 1)) (by int16410)
  change ∀ i, V.mem i N ↔ V.mem i Y ∧ ¬ V.mem i I at cut
  intro z zy
  apply Classical.byContradiction
  intro no
  obtain ⟨i,ni,least⟩ := V.laws.foundation N (fun e =>
    V.laws.empty_spec z (e ▸ (cut _).mpr ⟨zy,no⟩))
  obtain ⟨iy,out⟩ := (cut i).mp ni
  obtain ⟨ik,gi,lim⟩ := ord _ iy
  obtain ⟨U,_,_,_,_,f⟩ := sharp_actual_em_cut_at A (ord_mem test.bound.ord ik)
  obtain ⟨c,b,X,B,p,d,a,y,bi,eq,lx,lb,pc,dc,pd,nq,ng,am,new,esc,gap,all⟩ :=
    test.persistent og ag tail hv ik gi lim f out
  subst b
  have here := (gap i bi ((V.mem_succ _ _).mpr (.inr rfl))).2
  have below (t) (bt : V.mem (V.succ c) t) (ti : V.mem t i) :
      ¬ V.mem t Y ∧ ¬ sharpEMAdherent V H t := by
    obtain ⟨bad,off⟩ := gap t bt ((V.mem_succ _ _).mpr (.inl ti))
    exact ⟨fun ty => least _ ti ((cut _).mpr ⟨ty,bad⟩),off⟩
  obtain ⟨_,_,_,_,_,_,ht,it,g,miss⟩ := small _ iy here _ bi below _ _ _
    (sharp_actual_em_order_last f.1.2) lx lb p d a y pc dc pd nq ng am new esc
  exact miss (all _ _ _ _ _ _ ht it g)

end IU13B2.Dyadic.InternalTree.Loom
