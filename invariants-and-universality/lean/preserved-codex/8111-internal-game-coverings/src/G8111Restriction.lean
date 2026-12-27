import G8111Bank

/-! Whole and bounded strategy graphs on one tree, including reconstruction from arbitrary coherent rows. -/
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


variable {G : M.obj}

def Coherent (T : Tree M) (r : Prop) (G : M.obj) :=
  ExactSeq M G ∧ (∀ n : N M, Legal T r n.v (read M G n.v)) ∧
    ∀ n m : N M, m ≤ n → trim T r (read M G n.v) m = read M G m.v

theorem restrictions (a : Strategy T r s) :
    ∃ G, Coherent T r G ∧ ∀ n : N M, read M G n.v = trim T r s n := by
  obtain ⟨e,k⟩ := rows_spec (F:=fun n => trim T r s n)
    (trimD T r (V.const s) (Num.norm (V.root M)))
  refine ⟨_,⟨(exact_sequence _ _).mp e,fun n => ?_,fun n m h => ?_⟩,k⟩
  · rw [k]; exact Legal.trimmed a (down _)
  rw [k,k,Legal.trim_trim a (down n) h]

theorem assemble (e : Coherent T r G) :
    ∃ s, Strategy T r s ∧ (∀ n : N M, trim T r s n = read M G n.v) ∧
      ∀ t, Strategy T r t → (∀ n : N M, trim T r t n = read M G n.v) → t = s := by
  let F := fun x => read M (read M G (S (depth T x)).v) x
  have d : V (base M) F := ((V.const G).rd (depthD T (V.root M)).s.v).rd (V.root M)
  have b := draw_spec (turns T r M.omega) d
  let s := draw M (turns T r M.omega) F
  have a : Strategy T r s := by
    refine ⟨b.maps (fun x h => (e.2.1 _).1.2 x (here h)),fun x h => ?_⟩
    rw [b.get h]; exact (e.2.1 _).2 x (here h)
  have v (n : N M) : trim T r s n = read M G n.v := by
    apply (Legal.trimmed a (down n)).1.ext (e.2.1 n).1
    intro x h
    have l : depth T x < n := ((turns_iff _ _ _ _).mp h).2.2
    rw [trim_get _ h]
    refine (b.get (turns_sub T r (down n) x h)).trans ?_
    unfold F
    rw [← e.2.2 _ _ (Sle.mpr l),trim_get _ (here h)]
  exact ⟨s,a,v,fun _ k w => strategy_ext k a fun n => (w n).trans (v n).symm⟩

theorem extend_using (a : Legal T r n.v s) (b : Strategy T r t) :
    ∃ y, Strategy T r y ∧ trim T r y n = s := by
  let F := fun x => if M.mem x (turns T r n.v) then read M s x else read M t x
  let x := V.root M
  have d : V (base M) F := V.ite (x.mem (V.const _)) ((V.const _).rd x) ((V.const _).rd x)
  have e := draw_spec (turns T r M.omega) d
  have k (z) (h : M.mem z (turns T r M.omega)) : OptionAt T z (F z) := by
    unfold F
    split
    next l => exact ⟨a.1.2 _ l,a.2 _ l⟩
    next => exact ⟨b.1.2 _ h,b.2 _ h⟩
  have w : Strategy T r (draw M (turns T r M.omega) F) :=
    ⟨e.maps (fun _ h => (k _ h).1),fun _ h => by rw [e.get h]; exact (k _ h).2⟩
  refine ⟨_,w,(Legal.trimmed w (down n)).1.ext a.1 (fun z h => ?_)⟩
  exact (trim_get _ h).trans ((e.get (turns_sub T r (down n) z h)).trans (ite_eq_left h))

theorem extend_relative (z : Real M) {U : Tree (Packed.relative z)}
    {i : N (Packed.relative z)} {w : (Packed.relative z).obj} (a : Legal U r i.v w) :
    ∃ y, Strategy U r y ∧ trim U r y i = w := by
  obtain ⟨_,b⟩ := relative_strategies z U r
  exact extend_using a b

end IU8111DC.TreeGame
