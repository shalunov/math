import SharpActualEMCrossOpen
import SharpActualEMCrossUpper
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y i j K O C E S W Q D F T a b c d U Z N P
  R n s t l p y x u : V.obj} {H : V.obj → Prop} {G : SharpEMDecoder V}

/-- The full earlier carrier, at every possible lower endpoint, is now
available in the smaller-rank test. Only the upper tuple is frozen. -/
def sharpEMCrossTrial (G : SharpEMDecoder V) (A Y W Q T : V.obj) :=
  ∃ i j n s t K O C E S p d a b y,
    sharpEMCutFrame V A i K O C E S ∧ SharpEMFront V Y W i j n s t ∧
    SharpEMCrossMinimum G A Y W T j n s p ∧
    (∀ m, sharpEMBodyBound V d m → ∃ h, V.mem h m ∧ V.app a h = j ∧ V.app b h = i) ∧
    sharpEMCrossProfile G A Y W Q T i j n s t a b p d ∧
    ((sharpEMCrossEscape G W K Q T n s t p d a b y ∧
      (sharpEMGuarded G d → V.Ordinal y ∧ sharpEMLaterGuard V n s t b y)) ∨
     (sharpEMCrossEscape G W K Q T n t s p d b a y ∧
      (∀ l, V.mem l Y → V.mem l j → ∀ Z O C E S,
        sharpEMCutFrame V A l Z O C E S → ¬ V.mem y Z) ∧
      (∀ Z O C E S, sharpEMCutFrame V A j Z O C E S → V.mem y Z →
        ∃ b, V.mem b j ∧ ∀ l, V.mem b l → V.mem l j → ¬ V.mem l Y) ∧
      (sharpEMGuarded G d → V.Ordinal y ∧ (sharpEMLaterGuard V n s t a y ∨ V.mem y j))))

theorem SharpEMRealizationTest.cross_trial (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (cut : sharpEMCutFrame V A v W Q D F T) :
    ¬ sharpEMFrameGood V A W G.C T (fun x => V.mem x Y) ↔ sharpEMCrossTrial G A Y W Q T := by
  constructor
  · intro bad
    obtain ⟨j,n,s,p,i,K,O,C,E,S,t,a,b,mn,f,front,ab,diff⟩ := q.cross_minimum G cut bad
    obtain ⟨d,y,escape⟩ := mn.open_at q cut f front ab diff
    have dc := escape.elim (fun e => e.body) (fun e => e.body)
    have pd := escape.elim (fun e => e.edge) (fun e => e.edge)
    have profile := mn.profile q cut f front ab diff dc pd
    refine ⟨i,j,n,s,t,K,O,C,E,S,p,d,a,b,y,f,front,mn,
      front.cross_observed ab cut mn.code dc pd diff,profile,?_⟩
    rcases escape with low|high
    · refine .inl ⟨low,?_⟩
      intro guard
      obtain ⟨oy,r,h,rw,hn,e,yh⟩ := low.guard q cut f front.base front.lower guard
      have ne : h ≠ V.empty := by
        rintro rfl
        have ik := (sharp_actual_em_history_mark q.facts.mark f.1.1 (q.ord front.base).2.1
          (sharp_actual_em_order_last f.1.2)).2.2.1
        exact low.outside.1 (ik _ (front.lo ▸ yh))
      exact ⟨oy,r,h,rw,hn,ne,e.trans (front.rest _ hn ne).symm,front.rest _ hn ne,yh⟩
    have out := profile.upper q f high
    refine .inr ⟨high,out,fun _ _ _ _ _ => q.cross_isolation front.top out,?_⟩
    intro guard
    obtain ⟨oy,r,h,rw,hn,e,yh⟩ := high.guard q cut f front.base front.upper guard
    refine ⟨oy,?_⟩
    by_cases z : h = V.empty
    · subst h
      exact .inr (front.hi ▸ yh)
    have st := front.rest h hn z
    exact .inl ⟨r,h,rw,hn,z,e,st,st ▸ yh⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,f,front,mn,_,_,bad⟩ good
  have eq := (q.cross_front G cut f front).mpr fun _ _ h =>
    good _ front.base _ front.len _ _ front.upper front.lower _ _ h.1 h.2.1 h.2.2
  rcases bad with ⟨low,_⟩|⟨high,_⟩
  · exact low.no ((eq _ _ low.pair _ mn.code).mp low.yes)
  · exact high.no ((eq _ _ high.pair.symm _ mn.code).mpr high.yes)

end IU13B2.Dyadic.InternalTree.Loom
