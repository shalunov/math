import ScriptMap874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}

theorem sm_ad (z : ZF B.toSets) (ad : IU874.AD B.toSets) : IU.SmallTests.AD B.omega := by
  intro R P W hr hP hw
  have g (x) (hx : B.mem x R) : Graph (val B x) x := maps_val z ((sm_map z).mp ((hr x).mp hx))
  have w (a) (m : B.mem a W) : ∃ p q, pairPlay (M:=B) p q a := by
    obtain ⟨x,y,hx,hy,h⟩ := (hP a).mp (hw a m)
    exact ⟨_,_,_,_,g x hx,g y hy,sm_eq h⟩
  rcases paired_ad z ad W w with ⟨s,hs,win⟩|⟨s,hs,win⟩
  · obtain ⟨f,m,r⟩ := script_map z true hs hr
    refine .inl ⟨f,⟨m,?_⟩,?_⟩
    · intro x y a b i hx hy hi k
      obtain ⟨c,d⟩ := r _ _ hx
      obtain ⟨e,t⟩ := r _ _ hy
      let n : N B := ⟨i,hi⟩
      apply (sm_same z d t n).mpr
      have l := memory_agree (n:=n) true hs ⟨_,g x c⟩ ⟨_,g y e⟩
        (fun j h => (sm_same z (g x c) (g y e) j).mp (k _ h))
      simp only [send,act,l,ite_true]
    · intro y x h
      obtain ⟨c,d⟩ := r _ _ h
      apply (sm_play d (g y c)).mp
      apply (win _ _ ⟨_,d⟩ ⟨_,g y c⟩ ?_).mpr trivial
      intro n
      rw [ite_true]
      exact send_first hs ⟨_,g y c⟩ n
  · obtain ⟨f,m,r⟩ := script_map z false hs hr
    refine .inr ⟨f,⟨m,?_⟩,?_⟩
    · intro x y a b i hx hy hi k l
      obtain ⟨c,d⟩ := r _ _ hx
      obtain ⟨e,t⟩ := r _ _ hy
      let n : N B := ⟨i,hi⟩
      apply (sm_same z d t n).mpr
      have v := memory_agree (n:=n) false hs ⟨_,g x c⟩ ⟨_,g y e⟩
        (fun j h => (sm_same z (g x c) (g y e) j).mp (k _ h))
      simp only [send,act,v,Bool.false_eq_true,ite_false,(sm_same z (g x c) (g y e) n).mp l]
    · intro x y h k
      obtain ⟨c,d⟩ := r _ _ h
      apply (win _ _ ⟨_,g x c⟩ ⟨_,d⟩ ?_).mp ((sm_play (g x c) d).mpr k)
      intro n
      rw [ite_false]
      exact send_second hs ⟨_,g x c⟩ n

#print axioms sm_ad
end IU874.Link
