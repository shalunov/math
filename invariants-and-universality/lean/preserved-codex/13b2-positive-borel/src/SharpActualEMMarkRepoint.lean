import SharpActualEMSilverTrials
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ σ τ L M i j a u W O C E S n K : V.obj}

/-- Reserve the next slot for the mark, leaving the moving name at n
and the whole internally finite prefix untouched. -/
private theorem emRepointMark (p : sharpEMRealizingLevel V A γ σ τ L M i u W)
    (am : V.Map a V.omega K) (nw : V.mem n V.omega) (fixed : sharpEMFixedPart V A γ a n) :
    ∃ b, V.Map b V.omega W ∧ (∀ h, V.mem h n → V.app a h = V.app b h) ∧
      V.app b n = i ∧ V.app b (V.succ n) = A ∧
      ∀ h, V.mem h V.omega → ¬ V.mem h n → h ≠ V.succ n → V.app b h = i := by
  obtain ⟨d,dm,lo,hi⟩ := sharp_actual_em_repoint p am fixed
  have sw := V.laws.infinity.1.2 _ nw
  obtain ⟨_,_,_,_,put⟩ := sharp_actual_em_replace_at dm sw (X := W) (fun _ hw => hw)
  obtain ⟨bm,mark,other⟩ := put A p.height.2.2.2.1
  have keep (h) (hs : V.mem h (V.succ n)) :=
    other h (V.omega_ord.1 _ sw _ hs) (fun e => IU16410.not_self V _ (e ▸ hs))
  refine ⟨_,bm,?_,(keep _ ((V.mem_succ _ _).mpr (.inr rfl))).trans
    (hi _ nw (IU16410.not_self V _)),mark,fun h hw hn ne => (other _ hw ne).trans (hi _ hw hn)⟩
  intro h hn
  exact ((keep h ((V.mem_succ _ _).mpr (.inl hn))).trans
    (lo h (V.omega_ord.1 _ nw _ hn) hn)).symm

/-- The paired assignments share every fixed entry and the reserved
mark slot. They read the designated points at n in the same word. -/
theorem sharp_actual_em_repoint_mark_pair {v X Q D F T : V.obj}
    (p : sharpEMRealizingLevel V A γ σ τ L M i u W)
    (q : sharpEMRealizingLevel V A γ σ τ L M j v X)
    (f : sharpEMCutFrame V A u W O C E S) (g : sharpEMCutFrame V A v X Q D F T)
    (am : V.Map a V.omega K) (nw : V.mem n V.omega) (fixed : sharpEMFixedPart V A γ a n) :
    ∃ b b', V.Map b V.omega W ∧ V.Map b' V.omega X ∧
      (∀ h, V.mem h n → V.app a h = V.app b h) ∧
      (∀ h, V.mem h n → V.app a h = V.app b' h) ∧
      V.app b n = i ∧ V.app b' n = j ∧ V.app b (V.succ n) = A ∧ V.app b' (V.succ n) = A ∧
      ∀ c, V.mem c C → (V.atPair S c b ↔ V.atPair T c b') := by
  obtain ⟨b,bm,lo,pt,mark,hi⟩ := emRepointMark p am nw fixed
  obtain ⟨b',bm',lo',pt',mark',hi'⟩ := emRepointMark q am nw fixed
  refine ⟨b,b',bm,bm',lo,lo',pt,pt',mark,mark',?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,r⟩ := p
  obtain ⟨_,_,_,_,_,_,_,_,r'⟩ := q
  intro c cc
  refine sharp_actual_em_word_lift r r' f g bm bm' ?_ cc
  intro h hw
  by_cases hn : V.mem h n
  · rw [← lo _ hn,← lo' _ hn]
    exact .inl ⟨rfl,fixed h hn⟩
  by_cases hs : h = V.succ n
  · subst h
    exact .inl ⟨mark.trans mark'.symm,.inl mark⟩
  exact .inr ⟨hi _ hw hn hs,hi' _ hw hn hs⟩

/-- After pushing a trial, the three addresses read the trial, the
moving point and the mark. The remaining ordinary variables repeat
the mark, as in the constant environment. -/
theorem sharp_actual_em_mark_slots (V : ZFCModel.{0}) {n : V.obj} (nw : V.mem n V.omega) :
    ∃ t : Nat → V.obj, (∀ j, V.mem (t j) V.omega) ∧
      ∀ a b U i A y, V.Map a V.omega U → V.Map b V.omega U →
        V.app a n = i → V.app a (V.succ n) = A → sharpAssignmentPush V a b y →
        (fun j => V.app b (t j)) = push y (push i (V.env A)) := by
  have sw := V.laws.infinity.1.2 _ nw
  refine ⟨push V.empty (push (V.succ n) (V.env (V.succ (V.succ n)))),?_,?_⟩
  · intro j
    rcases j with _|_|j
    · exact V.laws.infinity.1.1
    · exact sw
    · exact V.laws.infinity.1.2 _ sw
  intro a b U i A y am bm ai ma pb
  funext j
  rcases j with _|_|j
  · exact map_at bm pb.1
  · exact (map_at bm (pb.2 _ _ _ nw rfl (am.2 _ nw).2)).trans ai
  · exact (map_at bm (pb.2 _ _ _ sw rfl (am.2 _ sw).2)).trans ma

end IU13B2.Dyadic.InternalTree.Loom
