import G8111Runs

/-! The diagonal of the internal transcript sequence is the unique play of the two strategies. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {A B X Y Z f g h p s x y : M.obj} {n m k : N M}
variable {T U R : Tree M} {r : Prop} {q t : M.obj}


def outcome (T : Tree M) (s t : M.obj) :=
  draw M M.omega (fun x => read M (playNode T s t (S (asN M x))) x)

theorem outcome_exact (T : Tree M) (s t : M.obj) :
    Exact M M.omega (fun x => read M (playNode T s t (S (asN M x))) x) (outcome T s t) :=
  draw_spec _ ((playNodeD T s t (Num.norm (V.root M)).s).rd (V.root M))

theorem outcome_get (T : Tree M) (s t : M.obj) (i : N M) :
    read M (outcome T s t) i.v = read M (playNode T s t (S i)) i.v := by
  rw [(outcome_exact T s t).get i.ok,asN_v]

theorem outcome_map (l : Strategy T True s) (d : Strategy T False t) :
    Maps M M.omega T.alphabet (outcome T s t) := by
  apply (outcome_exact T s t).maps
  intro x h
  let i : N M := ⟨x,h⟩
  rw [show asN M x = i from asN_v i]
  exact (transcript l d (S i)).1.2 _ (next i)

theorem outcome_cut (l : Strategy T True s) (d : Strategy T False t) (n : N M) :
    cut (outcome T s t) n = playNode T s t n := by
  have a := transcript l d n
  apply ((outcome_map l d).clip (down n)).extN a.1
  intro i e
  rw [clip_get _ e,outcome_get,(a.shorten (Sle.mpr e)).eq,cut_get _ (next i)]

theorem outcome_move (l : Strategy T True s) (d : Strategy T False t) (i : N M) :
    read M (outcome T s t) i.v = moveAt s t (cut (outcome T s t) i) i := by
  have v := transcript l d (S i)
  rw [outcome_get,v.2.2 i (next i),outcome_cut l d,(v.shorten (le_of_lt (next i))).eq]

theorem outcome_play (l : Strategy T True s) (d : Strategy T False t) :
    Path T (outcome T s t) ∧ Follows M True s (outcome T s t) ∧
      Follows M False t (outcome T s t) := by
  refine ⟨⟨outcome_map l d,fun n => ?_⟩,fun i _ v => ?_,fun i _ v => ?_⟩
  · rw [outcome_cut l d]; exact (transcript l d n).2.1
  · rw [outcome_move l d,moveAt,ite_eq_left v]
  rw [outcome_move l d,moveAt,ite_eq_right ((other_turn i).mp v)]

theorem outcome_unique (l : Strategy T True s) (d : Strategy T False t)
    (v : Path T p) (a : Follows M True s p) (b : Follows M False t p) :
    p = outcome T s t := by
  apply path_ext v (outcome_play l d).1
  intro n
  rw [outcome_cut l d]
  symm
  apply Transcript.eq
  refine ⟨v.1.clip (down n),v.2 n,fun i h => ?_⟩
  rw [cut_get _ h,v.1.cut_cut (down n) (le_of_lt h),moveAt]
  split
  next w => exact a i i.ok w
  next w => exact b i i.ok ((other_turn i).mpr w)

theorem winner_exclusive (a : HasWin T X True) (b : HasWin T X False) : False := by
  obtain ⟨s,l,w⟩ := a
  obtain ⟨t,d,g⟩ := b
  obtain ⟨v,k,j⟩ := outcome_play l d
  exact (g _ v j).mp ((w _ v k).mpr trivial)

end IU8111DC.TreeGame
