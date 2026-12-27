import LeastStage824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

def scale (M : Sets.{u}) (p : M.obj) (f : Formula) (a b : M.obj) :=
  M.mem a b ∧ ∃ X Y, level M p a X ∧ level M p b Y ∧
    ∀ s, env M X s → enough M p Y s f

def scaleF (f : Formula) (w z p a b : Nat) :=
  both (.mem a b) (someQ (someQ (both (F.levelF (w+2) (z+2) (p+2) (a+2) 1)
    (both (F.levelF (w+2) (z+2) (p+2) (b+2) 0)
      (.all (.imp (F.envF (w+3) 2 0) (F.enoughF f (w+3) (z+3) (p+3) 1 0)))))))

include h
theorem scale_ok (p : M.obj) (f : Formula) : presents M p (scale M p f) (scaleF f) := by
  intro v w z d a b u e t
  subst p
  have l := fun X Y k => F.level_ok h (push Y (push X v)) (w+2) (z+2) (d+2) (k+2) 1 u e
  have r := fun X Y => F.level_ok h (push Y (push X v)) (w+2) (z+2) (d+2) (b+2) 0 u e
  have m := fun X Y s => F.env_ok h (push s (push Y (push X v))) (w+3) 2 0 u
  have g := fun X Y s => F.enough_ok h f (push s (push Y (push X v))) (w+3) (z+3) (d+3) 1 0 u e
  simp only [scaleF,both_ok,mem_ok,some_ok,l,r,all_ok,imp_ok,m,g,push,scale]

theorem scale_total (p : M.obj) (f : Formula) {a : M.obj} (o : M.Ordinal a) :
    ∃ b, least M (scale M p f) a b := by
  let P := fun s b => ∃ Y, level M p b Y ∧ enough M p Y s f
  let q : RuleF := fun w z d i b =>
    someQ (both (F.levelF (w+1) (z+1) (d+1) (b+1) 0)
      (F.enoughF f (w+1) (z+1) (d+1) 0 (i+1)))
  have k : presents M p P q := by
    intro v w z d i b u e t
    unfold q
    rw [some_ok]
    refine exists_congr fun Y => ?_
    rw [both_ok,F.level_ok h (push Y v) (w+1) (z+1) (d+1) (b+1) 0 u e,
      F.enough_ok h f (push Y v) (w+1) (z+1) (d+1) 0 (i+1) u e]
    simp only [push,t]
  obtain ⟨X,x⟩ := level_exists h p _ o
  obtain ⟨b,ob,v⟩ := bound h (S := M.power (prodBound M M.omega X)) k (by
    intro s _
    obtain ⟨i,Y,r,t,g⟩ := enough_exists h p s f
    exact ⟨i,r,Y,t,g⟩)
  obtain ⟨c,r,t,m⟩ : ∃ c, M.Ordinal c ∧ M.mem a c ∧ M.sub b c := by
    rcases h.compare o ob with rfl|e|e
    · exact ⟨_,h.succ_ord o,(h.succ_iff ..).mpr (.inl rfl),fun _ g => (h.succ_iff ..).mpr (.inr g)⟩
    · exact ⟨b,ob,e,fun _ g => g⟩
    · exact ⟨_,h.succ_ord o,(h.succ_iff ..).mpr (.inl rfl),fun _ g =>
        (h.succ_iff ..).mpr (.inr (o.1 _ e _ g))⟩
  obtain ⟨Z,z⟩ := level_exists h p _ r
  refine least_exists h (scale_ok h p f) r ⟨t,X,Z,x,z,?_⟩
  intro s u
  obtain ⟨i,oi,ib,Y,y,d⟩ := v _ (env_bound h u)
  exact enough_up f (monotone h oi r (fun _ g => m _ (ib _ g)) y z) d
end Brief824.Relative
