import SharpActualEMFrontProfile
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A Y W i j n s t a b c p d v Q D E T γ σ L k : V.obj}
  {H : V.obj → Prop}

variable {G : SharpEMDecoder V} {y : V.obj}

def sharpEMLaterGuard (V : ZFCModel.{0}) (n s t a y : V.obj) :=
  ∃ r h, V.mem r V.omega ∧ V.mem h n ∧ h ≠ V.empty ∧
    V.app a r = V.app s h ∧ V.app s h = V.app t h ∧ V.mem y (V.app t h)

/-- A membership guard has to use an observed tuple position.
This holds for either orientation of the change. -/
theorem SharpEMRealizationTest.failed_guard
    (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (cut : sharpEMCutFrame V A v W Q D E T)
    (iy : V.mem i Y) (lt : sharpEMFrameLater V W (fun x => V.mem x Y) i n t)
    (bad : SharpEMTupleFailure G A W i n s t E T p d a b y)
    (least : sharpEMLeastFailure V W Q T d b y)
    (guard : sharpEMGuarded G d) :
    V.Ordinal y ∧ ∃ r h, V.mem r V.omega ∧ V.mem h n ∧
      V.app b r = V.app t h ∧ V.mem y (V.app t h) := by
  obtain ⟨l,r,z,lc,rc,zw,dl,dr,ml,mr⟩ := guard
  have bm := (sharp_actual_em_cut_stock cut _).mp bad.he
  obtain ⟨oi,gi,_⟩ := q.ord iy
  have ym : ¬ V.mem y A := fun ya => bad.outside.2.1 (oi.1 _ gi _ (q.facts.mark _ ya))
  have hit := (sharp_actual_em_fresh_guard G cut bm bad.body least bad.fresh ym
    _ _ lc rc dl dr).2.2 _ zw ml mr
  rcases bad.varies _ zw with ⟨eq,fx⟩|⟨h,hn,_,e⟩
  · rw [← eq] at hit
    rcases fx with e|small
    · exact (ym (e ▸ hit)).elim
    · exact (bad.outside.2.1 (oi.1 _ small _ hit)).elim
  have yh : V.mem y (V.app t h) := e.symm ▸ hit
  exact ⟨ord_mem (q.ord (lt.2.1 _ hn).1).1 yh,z,h,zw,hn,e.symm,yh⟩

theorem SharpEMRealizationTest.guard_lower
    (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (cut : sharpEMCutFrame V A v W Q D E T) (f : SharpEMFront V Y W i j n s t)
    (bad : SharpEMTupleFailure G A W i n s t E T p d a b y)
    (least : sharpEMLeastFailure V W Q T d b y)
    (guard : sharpEMGuarded G d) :
    V.Ordinal y ∧ sharpEMLaterGuard V n s t b y := by
  obtain ⟨oy,r,h,rw,hn,e,yh⟩ := q.failed_guard cut f.base f.lower bad least guard
  have ne : h ≠ V.empty := by
    rintro rfl
    exact bad.outside.2.1 (f.lo ▸ yh)
  have st := f.rest h hn ne
  exact ⟨oy,r,h,rw,hn,ne,e.trans st.symm,st,yh⟩

theorem SharpEMRealizationTest.guard_upper
    (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (cut : sharpEMCutFrame V A v W Q D E T) (f : SharpEMFront V Y W i j n s t)
    (profile : sharpEMFrontProfile G A Y W Q T i j n s t a b p d)
    (bad : SharpEMTupleFailure G A W i n t s E T p d b a y)
    (least : sharpEMLeastFailure V W Q T d a y) :
    (∀ l, V.mem l Y → V.mem l j → ¬ V.mem y l) ∧
    (sharpEMGuarded G d → V.Ordinal y ∧
      (sharpEMLaterGuard V n s t a y ∨ V.mem y j)) := by
  constructor
  · intro l ly lj yl
    rcases sharp_actual_em_receiver_compare (q.ord f.base).1 (q.ord ly).1 with e|il|li
    · exact bad.outside.2.1 (e.symm ▸ yl)
    · obtain ⟨_,_,_,_,_,_,inside,_⟩ := profile l ly (.inr il) lj
      exact bad.failed (inside y yl).1
    exact bad.outside.2.1 ((q.ord f.base).1.1 _ li _ yl)
  intro guard
  obtain ⟨oy,r,h,rw,hn,e,yh⟩ := q.failed_guard cut f.base f.upper bad least guard
  refine ⟨oy,?_⟩
  by_cases z : h = V.empty
  · subst h
    exact .inr (f.hi ▸ yh)
  have st := f.rest h hn z
  exact .inl ⟨r,h,rw,hn,z,e,st,st ▸ yh⟩

end IU13B2.Dyadic.InternalTree.Loom
