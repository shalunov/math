import IU11121Syntax

/-! Separation of the downward tests and construction of the restricted
sequence via the actual Replacement schema, with internal omega. -/
open IU16410
namespace IU11121.Forcing
open Syntax
variable {M : Sets.{0}} {x b f p a c : M.obj}

def Intersection (M : Sets.{0}) (p a c : M.obj) : Prop :=
  ∀ z, M.mem z c ↔ M.mem z p ∧ M.mem z a

theorem intersection (laws : M.ZFC) (p a : M.obj) : ∃ c, Intersection M p a c := by
  obtain ⟨c,hc⟩ := laws.separation (.mem 0 1) (fun _ => a) p
  exact ⟨c,hc⟩

theorem cap_event (laws : M.ZFC) (sig : Sigma M x b) (mp : M.mem p b) (ma : M.mem a b)
    (hc : Intersection M p a c) : M.mem c b := by
  obtain ⟨z,hz⟩ := difference laws p a
  have diff := sig.2.2.1
  apply diff _ _ _ mp (diff _ _ _ mp ma hz)
  intro w
  rw [hc,hz]
  exact ⟨fun h => ⟨h.1,fun g => g.2 h.2⟩,
    fun h => ⟨h.1,Classical.byContradiction fun n => h.2 ⟨h.1,n⟩⟩⟩

theorem downward_code (laws : M.ZFC) (mf : M.Map f M.omega b) :
    ∃ d, ∀ q, M.mem q d ↔ M.mem q b ∧ ∃ n, M.mem n M.omega ∧ M.sub q (M.app f n) := by
  -- Environment after the two quantifiers is [a,n,q,f,ω,...].
  let r := ex (ex (both (.mem 1 4) (both (entry 3 1 0) (subset 2 0))))
  obtain ⟨d,hd⟩ := laws.separation r (push f (fun _ => M.omega)) b
  refine ⟨d,fun q => (hd q).trans (and_congr_right fun _ => ?_)⟩
  simp only [r,holds_ex,holds_both,holds_entry M _ laws,subset,Formula.holds,push]
  constructor
  · rintro ⟨n,y,hn,e,h⟩
    exact ⟨n,hn,map_unique laws mf e ▸ h⟩
  · rintro ⟨n,hn,h⟩
    exact ⟨n,_,hn,(mf.2 n hn).2,h⟩

theorem restricted_sequence (laws : M.ZFC) (sig : Sigma M x b) (mp : M.mem p b)
    (mf : M.Map f M.omega b) :
    ∃ g, M.Map g M.omega b ∧ ∀ n, M.mem n M.omega →
      Intersection M p (M.app f n) (M.app g n) := by
  -- Environment after the quantifiers is [c,a,t,n,f,p,...].
  let r := ex (ex (both (entry 4 3 1) (both (cap 5 1 0) (ordered 3 0 2))))
  let s := push f (fun _ => p)
  have test (n t : M.obj) (hn : M.mem n M.omega) :
      r.holds M.mem (push t (push n s)) ↔
        ∃ v, Intersection M p (M.app f n) v ∧ t = M.ordered n v := by
    simp only [r,s,holds_ex,holds_both,holds_entry M _ laws,holds_cap,
      holds_ordered M _ laws,push]
    constructor
    · rintro ⟨u,v,e,h,eq⟩
      obtain rfl := map_unique laws mf e
      exact ⟨v,h,eq⟩
    · rintro ⟨v,h,eq⟩
      exact ⟨_,v,(mf.2 n hn).2,h,eq⟩
  have total (n : M.obj) (hn : M.mem n M.omega) :
      ∃ t, r.holds M.mem (push t (push n s)) ∧ ∀ u, r.holds M.mem (push u (push n s)) → u = t := by
    obtain ⟨v,hv⟩ := intersection laws p (M.app f n)
    refine ⟨_,(test _ _ hn).mpr ⟨v,hv,rfl⟩,?_⟩
    intro u h
    obtain ⟨w,hw,rfl⟩ := (test _ _ hn).mp h
    exact congrArg (M.ordered n) (laws.ext _ _ fun z => (hw z).trans (hv z).symm)
  obtain ⟨g,hg⟩ := laws.replacement r s M.omega total
  have pair {n v} (h : M.atPair g n v) : M.mem n M.omega ∧ Intersection M p (M.app f n) v := by
    obtain ⟨i,hi,ht⟩ := (hg _).mp h
    obtain ⟨w,hw,e⟩ := (test _ _ hi).mp ht
    obtain rfl := first_field laws e
    obtain rfl := second_field laws e
    exact ⟨hi,hw⟩
  have application {n v} (h : M.atPair g n v) : M.app g n = v :=
    laws.application _ _ _ h fun w hw => laws.ext _ _
      fun z => ((pair hw).2 z).trans ((pair h).2 z).symm
  have get (n) (hn : M.mem n M.omega) : M.atPair g n (M.app g n) := by
    obtain ⟨t,ht,_⟩ := total n hn
    obtain ⟨v,_,e⟩ := (test _ _ hn).mp ht
    subst t
    have h : M.atPair g n v := (hg _).mpr ⟨n,hn,ht⟩
    rw [application h]
    exact h
  refine ⟨g,⟨?_,?_⟩,fun n hn => (pair (get n hn)).2⟩
  · intro t ht
    obtain ⟨n,hn,h⟩ := (hg _).mp ht
    obtain ⟨v,_,rfl⟩ := (test _ _ hn).mp h
    exact ⟨n,hn,congrArg (M.ordered n) (application ht).symm⟩
  · intro n hn
    exact ⟨cap_event laws sig mp (mf.2 _ hn).1 (pair (get n hn)).2,get n hn⟩

end IU11121.Forcing
