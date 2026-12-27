import Heights824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

/-- An extension of an internal finite parameter list. The containing
set may grow when an unbounded quantifier supplies a new element. -/
def extend (M : Sets.{u}) (s x t : M.obj) := ∃ Y, cons M Y s x t

/-- One external formula instance relativized to the class of levels.
The recursion is on actual standard syntax. -/
def instanceAt (M : Sets.{u}) (p s : M.obj) : Formula → Prop
  | .eq i j => ∃ x, M.atPair s (number M i) x ∧ M.atPair s (number M j) x
  | .mem i j => ∃ x y, M.atPair s (number M i) x ∧ M.atPair s (number M j) y ∧ M.mem x y
  | .bot => False
  | .imp f g => instanceAt M p s f → instanceAt M p s g
  | .all f => ∀ x, inside M p x → ∀ t, extend M s x t → instanceAt M p t f

def enough (M : Sets.{u}) (p Y s : M.obj) : Formula → Prop
  | .imp f g => enough M p Y s f ∧ enough M p Y s g
  | .all f => enough M p Y s f ∧
      (¬ instanceAt M p s (.all f) → ∃ x t, M.mem x Y ∧ extend M s x t ∧ ¬instanceAt M p t f)
  | _ => True

variable {p X Y s : M.obj}
include h
theorem extend_exists (es : env M X s) (x : M.obj) : ∃ t, extend M s x t := by
  let Z := cup M X (M.singleton x)
  obtain ⟨n,m,g⟩ := es
  have u : env M Z s := ⟨n,m,g.1,fun i l =>
    ⟨(cup_ok h ..).mpr (.inl (g.2 _ l).1),(g.2 _ l).2⟩⟩
  obtain ⟨t,e⟩ := push_env h u (x := x) ((cup_ok h ..).mpr (.inr ((h.pair_spec ..).mpr (.inl rfl))))
  exact ⟨t,Z,e⟩

theorem instance_iff (p : M.obj) (f : Formula) {v : Nat → M.obj}
    (es : env M X s) (m : fits M s v (width f)) :
    instanceAt M p s f ↔ interp M (inside M p) v f := by
  induction f generalizing X v s with
  | eq i j =>
    have a := m i (by simp only [width]; omega)
    have b := m j (by simp only [width]; omega)
    obtain ⟨_,_,g⟩ := es
    rw [instanceAt,interp]
    constructor
    · rintro ⟨x,k,l⟩
      exact ((h.fmap g a).2.symm.trans (h.fmap g k).2).trans
        ((h.fmap g l).2.symm.trans (h.fmap g b).2)
    · exact fun e => ⟨_,e ▸ a,b⟩
  | mem i j =>
    have a := m i (by simp only [width]; omega)
    have b := m j (by simp only [width]; omega)
    obtain ⟨_,_,g⟩ := es
    rw [instanceAt,interp]
    constructor
    · rintro ⟨x,y,k,l,t⟩
      rw [(h.fmap g k).2.symm.trans (h.fmap g a).2,(h.fmap g l).2.symm.trans (h.fmap g b).2] at t
      exact t
    · exact fun e => ⟨_,_,a,b,e⟩
  | bot => exact Iff.rfl
  | imp f g ih jh =>
    rw [instanceAt,interp]
    exact imp_congr (ih es fun i e => m i (by simp only [width]; omega))
      (jh es fun i e => m i (by simp only [width]; omega))
  | all f ih =>
    rw [instanceAt,interp]
    have r : ∀ x t, extend M s x t →
        (instanceAt M p t f ↔ interp M (inside M p) (push x v) f) := by
      rintro x t ⟨Z,b⟩
      exact ih b.1 fun i d => fits_push h m b i (Nat.lt_succ_of_lt d)
    constructor
    · intro a x l
      obtain ⟨t,e⟩ := extend_exists h es x
      exact (r x t e).mp (a x l t e)
    · exact fun a x l t e => (r x t e).mpr (a x l)

omit h in
theorem enough_up (f : Formula) (u : M.sub X Y) (v : enough M p X s f) :
    enough M p Y s f := by
  induction f with
  | imp _ _ a b => exact ⟨a v.1,b v.2⟩
  | all _ a =>
    refine ⟨a v.1,?_⟩
    intro z
    obtain ⟨x,t,k,b⟩ := v.2 z
    exact ⟨x,t,u _ k,b⟩
  | _ => trivial

theorem enough_exists (p s : M.obj) (f : Formula) :
    ∃ a X, M.Ordinal a ∧ level M p a X ∧ enough M p X s f := by
  have base : ∃ a X, M.Ordinal a ∧ level M p a X := by
    obtain ⟨Y,t⟩ := level_exists h p _ h.omega_ord
    exact ⟨_,_,h.omega_ord,t⟩
  induction f with
  | imp f g ih jh =>
    obtain ⟨a,X,o,l,e⟩ := ih
    obtain ⟨b,Y,r,k,u⟩ := jh
    rcases h.compare o r with rfl|v|v
    · obtain rfl := level_unique h p _ o X Y l k
      exact ⟨_,_,o,l,e,u⟩
    · exact ⟨_,_,r,k,enough_up f (monotone h o r (r.1 _ v) l k) e,u⟩
    · exact ⟨_,_,o,l,e,enough_up g (monotone h r o (o.1 _ v) k l) u⟩
  | all f ih =>
    obtain ⟨a,X,o,l,e⟩ := ih
    by_cases z : instanceAt M p s (.all f)
    · exact ⟨_,_,o,l,e,fun t => False.elim (t z)⟩
    have u : ∃ x t, inside M p x ∧ extend M s x t ∧ ¬instanceAt M p t f :=
      Classical.byContradiction fun bad => z fun x k t m =>
        Classical.byContradiction fun b => bad ⟨x,t,k,m,b⟩
    obtain ⟨x,t,y,m,b⟩ := u
    obtain ⟨i,Y,q,g,r,w⟩ := common_level h (level_inside h o l) y
    exact ⟨_,_,q,g,enough_up f (transitive h q g _ r) e,fun _ => ⟨_,_,w,m,b⟩⟩
  | _ =>
    obtain ⟨a,X,o,l⟩ := base
    exact ⟨_,_,o,l,trivial⟩
end Brief824.Relative
