import TraceStep1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Canonical
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {n P ord h j s a t k i l b w v u : S.{u}} {keys : List S.{u}}

/-- An auxiliary family of suffix values, before the graph is formed.
Values outside the closed interval [0,keys.length] have no significance. -/
def Suffixes (H : Hosts V) (C : Coding V O K Rl) (h j s a t k : S.{u})
    (keys : List S.{u}) (u : S.{u}) (f : ℕ → S.{u}) :=
  f 0 = u ∧ (∀ r, r ≤ keys.length → f r ∈ H.pool) ∧ H.one h (f keys.length) ∧
    ∀ r (hr : r < keys.length), ∃ x ∈ H.pool,
      H.atSlot C h j s a t keys[r] k x ∧ H.mul h x (f (r+1)) (f r)

theorem suffixesOfWord (hu : u ∈ H.pool) (g : H.word C h j s a t k keys u) :
    ∃ f, Suffixes H C h j s a t k keys u f := by
  induction keys generalizing u with
  | nil =>
    exact ⟨fun _ => u,rfl,fun _ _ => hu,g,fun _ hlt => False.elim (Nat.not_lt_zero _ hlt)⟩
  | cons l ls ih =>
    obtain ⟨x,hx,slot,y,hy,tail,mul⟩ := g
    obtain ⟨f,rfl,inside,term,step⟩ := ih hy tail
    let F : ℕ → S.{u} := fun r => match r with
      | 0 => u
      | i+1 => f i
    refine ⟨F,rfl,?_,term,?_⟩
    · rintro (_|r) hr
      · exact hu
      exact inside _ (Nat.le_of_succ_le_succ hr)
    rintro (_|r) hr
    · exact ⟨_,hx,slot,mul⟩
    exact step r (Nat.lt_of_succ_lt_succ hr)

theorem wordOfSuffixes {f : ℕ → S.{u}} (g : Suffixes H C h j s a t k keys u f) :
    H.word C h j s a t k keys u := by
  induction keys generalizing f u with
  | nil =>
    obtain ⟨rfl,_,unit,_⟩ := g
    exact unit
  | cons l ls ih =>
    obtain ⟨rfl,inside,unit,step⟩ := g
    obtain ⟨x,hx,slot,mul⟩ := step 0 (Nat.succ_pos _)
    refine ⟨x,hx,slot,f 1,inside 1 (Nat.succ_le_succ (Nat.zero_le _)),
      ih (f := fun r => f (r+1)) ⟨rfl,?_,unit,?_⟩,mul⟩
    · exact fun i hi => inside _ (Nat.succ_le_succ hi)
    exact fun i hi => step (i+1) (Nat.succ_lt_succ hi)

theorem traceOfWord (c : Frame V m) (down : ∀ n ∈ O, Normalize.sub n O)
    (q : Positions V N n P ord keys) (hu : u ∈ H.pool)
    (g : H.word C h j s a t k keys u) : RawWordTrace H C N n P ord h j s a t k u := by
  obtain ⟨f,zero,inside,unit,step⟩ := suffixesOfWord hu g
  obtain ⟨v,hv,fn,r⟩ := clockGraph c C.omega down H.poolIn
    (N := N) (.refl (N.tick (keys.length+1))) (fun i => f i.val)
    (fun i => inside _ (Nat.le_of_lt_succ i.isLt))
  have edge (i) (hi : i ≤ keys.length) : pairSet (N.tick i) (f i) ∈ v :=
    r ⟨i,Nat.lt_succ_of_le hi⟩
  refine ⟨v,hv,(PSet.Mem.congr_left q.size).mpr (N.mem _),q.order,
    ⟨_,N.mem _,successor q.size,fn⟩,zero ▸ edge 0 (Nat.zero_le _),
    ⟨_,inside _ le_rfl,(PSet.Mem.congr_left (pairSet_congr q.size (.refl _))).mpr
      (edge _ le_rfl),unit⟩,?_⟩
  intro i hi
  obtain ⟨r,e⟩ := (ticks down q.size).mp hi
  obtain ⟨x,hx,slot,mul⟩ := step _ r.isLt
  have z := q.reads _ r.isLt
  exact ⟨_,N.mem _,successor e,_,(typed q.order.1.1 z).2,
    (PSet.Mem.congr_left (pairSet_congr e (.refl _))).mpr z,_,hx,slot,
    _,inside _ r.isLt.le,(PSet.Mem.congr_left (pairSet_congr e (.refl _))).mpr
      (edge _ r.isLt.le),_,inside _ r.isLt,edge _ r.isLt,mul⟩

end IU1795.Ordinary.Canonical
end
