import SharpMarkedInnerRelation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop}

def sharpBAtomic (om U EqL EqR MemL MemR Mark Par c g : Nat) : SharpBoundedFormula :=
  let a : SharpBoundedFormula := .someMem om (.someMem (om+1) (.someMem (U+2)
    ((sharpBAtPair (EqL+3) (c+3) 2).and ((sharpBAtPair (EqR+3) (c+3) 1).and
      ((sharpBAtPair (g+3) 2 0).and (sharpBAtPair (g+3) 1 0))))))
  let b : SharpBoundedFormula := .someMem om (.someMem (om+1) (.someMem (U+2) (.someMem (U+3)
    ((sharpBAtPair (MemL+4) (c+4) 3).and ((sharpBAtPair (MemR+4) (c+4) 2).and
      ((sharpBAtPair (g+4) 3 1).and ((sharpBAtPair (g+4) 2 0).and (.mem 1 0))))))))
  let d : SharpBoundedFormula := .someMem om (.someMem (U+1) ((sharpBAtPair (Mark+2) (c+2) 1).and
        ((sharpBAtPair (g+2) 1 0).and (.mem 0 (Par+2)))))
  a.or (b.or d)

theorem sharp_batomic_sat (s : Nat → V.obj) (om U EqL EqR MemL MemR Mark Par c g : Nat)
    (ω : s om = V.omega) (m : V.Map (s g) V.omega (s U)) :
    (sharpBAtomic om U EqL EqR MemL MemR Mark Par c g).sat V s ↔
      sharpAtomic V (s EqL) (s EqR) (s MemL) (s MemR) (s Mark) (s Par) (s c) (s g) := by
  unfold sharpBAtomic sharpAtomic
  simp only [SharpBoundedFormula.sat_or,SharpBoundedFormula.sat_someMem,SharpBoundedFormula.sat_and,
    sharp_bat_pair_sat,SharpBoundedFormula.sat]
  have inω (i : V.obj) (h : V.mem i V.omega) : V.mem i (s om) := ω.symm ▸ h
  constructor
  · rintro (⟨i,_,j,_,x,_,h⟩|(⟨i,_,j,_,x,_,y,_,h⟩|⟨i,_,x,_,h⟩))
    · exact .inl ⟨i,j,x,h⟩
    · exact .inr (.inl ⟨i,j,x,y,h⟩)
    · exact .inr (.inr ⟨i,x,h⟩)
  · rintro (⟨i,j,x,h,k,gx,gy⟩|(⟨i,j,x,y,h,k,gx,gy,xy⟩|⟨i,x,h,gx,xp⟩))
    · obtain ⟨io,xU⟩ := pair_domain m gx
      exact .inl ⟨i,inω _ io,j,inω _ (pair_domain m gy).1,x,xU,h,k,gx,gy⟩
    · obtain ⟨io,xU⟩ := pair_domain m gx
      obtain ⟨jo,yU⟩ := pair_domain m gy
      exact .inr (.inl ⟨i,inω _ io,j,inω _ jo,x,xU,y,yU,h,k,gx,gy,xy⟩)
    · obtain ⟨io,xU⟩ := pair_domain m gx
      exact .inr (.inr ⟨i,inω _ io,x,xU,h,gx,xp⟩)

theorem sharp_inner_atomic_graph (Z : SharpActualInnerZF V I)
    {D C E U EqL EqR MemL MemR Mark Par : V.obj}
    (dc : I D) (cc : I C) (ec : I E) (uc : I U) (el : I EqL) (er : I EqR)
    (ml : I MemL) (mr : I MemR) (mark : I Mark) (par : I Par)
    (nodes : V.Product C E D) (env : ∀ g, V.mem g E → V.Map g V.omega U) :
    ∃ A, I A ∧ ∀ p, V.mem p A ↔ V.mem p D ∧
      ∃ c g, p = V.ordered c g ∧ sharpAtomic V EqL EqR MemL MemR Mark Par c g := by
  let s := push C (push E (push V.omega (push U (push EqL
    (push EqR (push MemL (push MemR (push Mark (V.env Par)))))))))
  have sc (n : Nat) : I (s n) := by
    rcases n with _|_|_|_|_|_|_|_|_|n
    · exact cc
    · exact ec
    · exact Z.ordinals _ V.omega_ord
    · exact uc
    · exact el
    · exact er
    · exact ml
    · exact mr
    · exact mark
    · exact par
  obtain ⟨A,ac,ra⟩ := sharp_inner_bounded_separation Z dc
    (sharpBPairAt 1 2 (sharpBAtomic 5 6 7 8 9 10 11 12 1 0)) s sc
  refine ⟨A,ac,fun p => (ra p).trans (and_congr_right fun pd => ?_)⟩
  rw [sharp_bpair_at_sat]
  constructor
  · rintro ⟨c,g,_,ge,eq,h⟩
    exact ⟨c,g,eq,(sharp_batomic_sat _ _ _ _ _ _ _ _ _ _ _ rfl (env g ge)).mp h⟩
  · rintro ⟨c,g,eq,h⟩
    obtain ⟨k,t,kc,te,et⟩ := (nodes p).mp pd
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (eq.symm.trans et)
    exact ⟨c,g,kc,te,eq,(sharp_batomic_sat _ _ _ _ _ _ _ _ _ _ _ rfl (env g te)).mpr h⟩

end IU13B2.Dyadic.InternalTree.Loom
