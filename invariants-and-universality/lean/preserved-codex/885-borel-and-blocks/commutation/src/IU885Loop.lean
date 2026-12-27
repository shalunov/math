import IU885Initialize
import IU885Table

/-! A register loop reads a marked cell, halts with the answer when
available, or consumes another input bit and returns to the same label. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF Column Machine
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {k i r n w p a b t c d q X : M}
noncomputable section

def Live (p X i a w n : M) := ∃ R, At p X i a R ∧ edge R ∅ₘ w ∧
  edge R (num 1) ∅ₘ ∧ edge R (num 2) n

theorem p21 : PairOK (num 2 : M) (num 1) :=
  ⟨num_nat 2,num_nat 1,(num_ne (by decide : 1 < 2)).symm⟩

theorem p02 : (∅ₘ : M) ≠ num 2 := num_ne (by decide : 0 < 2)

theorem move0 (h : Live p X i a w n) (u : Do p a b ∅ₘ (num 1) w t) :
    Live p X i b t n := by
  obtain ⟨_,l,x,y,z⟩ := h
  obtain ⟨_,k,r⟩ := u _ _ _ l x y
  exact ⟨_,k,r.1,r.2 _ _ (Ne.symm pair01.2.2) y,r.2 _ _ p02.symm z⟩

theorem move2 (h : Live p X i a w n) (u : Do p a b (num 2) (num 1) n t) :
    Live p X i b w t := by
  obtain ⟨_,l,x,y,z⟩ := h
  obtain ⟨_,k,r⟩ := u _ _ _ l z y
  exact ⟨_,k,r.2 _ _ p02 x,r.2 _ _ (Ne.symm p21.2.2) y,r.1⟩

def ExitBit (p X i v : M) :=
  (v ∈ₘ X ∧ Runs p X i (num 1)) ∨ (¬v ∈ₘ X ∧ Runs p X i ∅ₘ)

def AdvanceTo (p a b : M) (d : Bool) :=
  ∀ X i (w n : Index M), Live p X i a (port false w).val (push true n).val →
    Live p X i b (push true (push d w)).val (succ n.val)

theorem half_at (d : Bool) (x : Index M) : half (push d x) = x :=
  (push_inj (rebuild (push d x))).2.symm

theorem half_comp {j l : M} (e : PairOK j l) : Comp j l half := by
  apply by_bit e
  intro d
  simpa only [half_at] using (show Comp j l (fun x => x) from comp_id e)

theorem advance_code (ha : a ∈ₘ ωₘ) (hb : b ∈ₘ ωₘ) (d : Bool) :
    Build a (fun P => AdvanceTo P a b d) := by
  have q := half_comp (pair01 (M:=M))
  have u := combine pair01 (combine pair01 (combine pair01 q q) q)
    (combine pair01 (push_comp pair01 d) (push_comp pair01 true))
  have v := combine (p21 (M:=M)) (half_comp p21) (inc_comp p21)
  refine link (L:=fun m P => Action P a m ∅ₘ (num 1)
      (fun w => push true (push d (half (half (half w))))))
    (R:=fun m P => Action P m b (num 2) (num 1) (fun n => nxt (half n)))
    (fun m hm => u a m ha hm) (fun m hm => v m b hm hb) ?_
  intro m _ P f g X i w n h
  have l := move2 (move0 h (f _)) (g _)
  simp only [port,half_at] at l
  exact l

def ReadNext (p a b : M) :=
  ∀ X i (w n : Index M), Live p X i a (port false w).val n.val →
    ∃ d : Bool, ((push true n).val ∈ₘ X ↔ d = true) ∧
      Live p X i b (push true (push d w)).val (succ n.val)

theorem read_code (ha : a ∈ₘ ωₘ) (hb : b ∈ₘ ωₘ) : Build a (fun P => ReadNext P a b) := by
  refine link (L:=fun m P => Push P a m (num 2) (num 1) true)
    (R:=fun m P => ∀ X i (w n : Index M), Live P X i m (port false w).val (push true n).val →
      ∃ d : Bool, ((push true n).val ∈ₘ X ↔ d = true) ∧
        Live P X i b (push true (push d w)).val (succ n.val))
    (fun m hm => push_emit p21 ha hm true) ?_
    (fun _ _ _ t l X i w n h => l X i w n (move2 h (t n)))
  intro m _
  refine fork (L:=fun u v P => CodeAt P m (num 4) (num 2) u v)
    (T:=fun u P => AdvanceTo P u b true) (V:=fun v P => AdvanceTo P v b false)
    (fun _ _ hu hv => code (num_lt (by decide : 4 < 5)) (num_nat 2) hu hv _)
    (fun _ hu => advance_code hu hb true) (fun _ hv => advance_code hv hb false) ?_
  rintro u v hu hv P k l t X i w n ⟨R,h,x,y,z⟩
  by_cases e : (push true n).val ∈ₘ X
  · exact ⟨true,iff_of_true e rfl,l X i w n ⟨R,h.ask k hu z (.inl ⟨e,rfl⟩),x,y,z⟩⟩
  · exact ⟨false,iff_of_false e (by decide),t X i w n ⟨R,h.ask k hv z (.inr ⟨e,rfl⟩),x,y,z⟩⟩

def FinishAt (p a : M) := ∀ X i (w : Index M) n, Live p X i a (port false w).val n →
  ExitBit p X i (port true w).val

theorem finish_code (ha : a ∈ₘ ωₘ) : Build a (fun P => FinishAt P a) := by
  have q := half_comp (pair01 (M:=M))
  have l := combine pair01 (combine pair01 (combine pair01 q q) q)
    (combine pair01 (push_comp pair01 true) (combine pair01
      (push_comp pair01 false) (push_comp pair01 false)))
  refine link (L:=fun m P => Action P a m ∅ₘ (num 1) (fun x => port true (half (half (half x)))))
    (R:=fun m P => Answer P m) (fun m hm => l a m ha hm) (fun m _ => answer m) ?_
  intro m _ P f j X i w n h
  have e := move0 h (f _)
  simp only [port,half_at] at e
  obtain ⟨_,o,x,_⟩ := e
  exact j _ _ _ _ o x

def Loop (p a : M) := ∀ X i (w n : Index M), Live p X i a w.val n.val →
  ((port false w).val ∈ₘ X → ExitBit p X i (port true w).val) ∧
  (¬(port false w).val ∈ₘ X → ∃ d : Bool, ((push true n).val ∈ₘ X ↔ d = true) ∧
    Live p X i a (push true (push d w)).val (succ n.val))

theorem loop_code (ha : a ∈ₘ ωₘ) : Build a (fun P => Loop P a) := by
  have l := combine (pair01 (M:=M)) (push_comp pair01 false)
    (combine pair01 (push_comp pair01 false) (push_comp pair01 false))
  refine link (L:=fun m P => Action P a m ∅ₘ (num 1) (port false))
    (R:=fun m P => ∃ u v, u ∈ₘ ωₘ ∧ v ∈ₘ ωₘ ∧ CodeAt P m (num 4) ∅ₘ u v ∧
      FinishAt P u ∧ ReadNext P v a) (fun m hm => l a m ha hm) ?_ ?_
  · intro m _
    exact fork (L:=fun u v P => CodeAt P m (num 4) ∅ₘ u v)
      (T:=fun u P => FinishAt P u) (V:=fun v P => ReadNext P v a)
      (fun _ _ hu hv => code (num_lt (by decide : 4 < 5)) zero_nat hu hv _)
      (fun _ hu => finish_code hu) (fun _ hv => read_code hv ha)
      (fun u v hu hv _ k t f => ⟨u,v,hu,hv,k,t,f⟩)
  rintro m _ P f ⟨u,v,hu,hv,k,d,e⟩ X i w n h
  obtain ⟨R,t,x,y,z⟩ := move0 h (f w)
  exact ⟨fun q => d X i w _ ⟨R,t.ask k hu x (.inl ⟨q,rfl⟩),x,y,z⟩,
    fun q => e X i w n ⟨R,t.ask k hv x (.inr ⟨q,rfl⟩),x,y,z⟩⟩

end
end InvariantsUniversality.Internal884.Q885
