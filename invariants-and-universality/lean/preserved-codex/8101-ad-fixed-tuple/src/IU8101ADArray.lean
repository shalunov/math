import IU8101PointCodes

/-! For a single tuple in the product of the quotients, form an internal
sequence of nonempty sets of reals, apply AD in the very same model and
uniquely decode an internal array in the original varying carriers.
This is the initial-array step of §8.10.1. -/
open IU16410 IU823FO
open IU641.FO (pick_set IsSeq seq_exists seq_read countable_choice_reals)
noncomputable section
namespace IU8101.FO
universe u
set_option maxHeartbeats 1700000
set_option maxRecDepth 4100
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

/-- Outside the requested domain the sole option is the empty real. -/
def row (M : Model.{u}) (Dm C I t i : M.obj) :=
  pick M.empty fun R => ∀ r, M.mem r R ↔ M.mem r (M.power M.omega) ∧
    ((M.mem i I ∧ ∃ x, M.mem x (read M t i) ∧
      r = code M (read M Dm i) (read M C i) x) ∨ (¬ M.mem i I ∧ r = M.empty))

theorem mem_row (M : Model.{u}) (Dm C I t i r : M.obj) :
    M.mem r (row M Dm C I t i) ↔ M.mem r (M.power M.omega) ∧
      ((M.mem i I ∧ ∃ x, M.mem x (read M t i) ∧
        r = code M (read M Dm i) (read M C i) x) ∨ (¬ M.mem i I ∧ r = M.empty)) := by
  apply pick_set
  apply sep
  repeat' first | with_reducible apply codeV | fo1

theorem rowV (Dm C I t : M.obj) {i : Γ → M.obj} (h : V A i) :
    V A (fun a => row M Dm C I t (i a)) := by
  unfold row
  apply V.pick (V.const _)
  repeat' first | with_reducible apply codeV | fo1

theorem row_nonempty {X E I t : M.obj} (e : Family M X E) (u : M.sub I M.omega)
    (ht : M.mem t (Q M X E I)) (Dm C i : M.obj) :
    ∃ r : Real M, M.mem r.v (row M Dm C I t i) := by
  by_cases a : M.mem i I
  · obtain ⟨x,hx,h⟩ := ((mem_Q _ _ _ _ _).mp ht).2 i a
    have b : M.mem x (read M t i) := by
      rw [h,mem_fiber]
      exact ⟨hx,(e.2.2 i (u i a)).1 x hx⟩
    have cr := code_real M (read M Dm i) (read M C i) x
    exact ⟨⟨_,cr⟩,(mem_row _ _ _ _ _ _ _).mpr
      ⟨(M.power_spec _ _).mpr cr,.inl ⟨a,x,b,rfl⟩⟩⟩
  · have cr : M.sub M.empty M.omega := fun x h => (M.empty_spec x h).elim
    exact ⟨⟨_,cr⟩,(mem_row _ _ _ _ _ _ _).mpr
      ⟨(M.power_spec _ _).mpr cr,.inr ⟨a,rfl⟩⟩⟩

/-- Both the family fed to choice and the resulting real sequence
have actual graph witnesses. No external sequence of class representatives
or class enumerations enters this statement. -/
theorem chosen_codes {X E I t : M.obj} (ad : AD M) (e : Family M X E)
    (u : M.sub I M.omega) (ht : M.mem t (Q M X E I)) (Dm C : M.obj) :
    ∃ f s, IsSeq (fun i : N M => row M Dm C I t i.v) f ∧ On M M.omega s ∧
      ∀ i, M.mem i M.omega → M.mem (read M s i) (read M f i) := by
  obtain ⟨f,hf⟩ := seq_exists (x:=fun i : N M => row M Dm C I t i.v)
    (rowV Dm C I t (Num.norm (V.root M)).v)
  have ne (i : N M) : ∃ r : Real M, M.mem r.v (read M f i.v) := by
    rw [seq_read hf]
    exact row_nonempty e u ht Dm C i.v
  obtain ⟨r,⟨s,hs⟩,hr⟩ := countable_choice_reals M ad f ne
  refine ⟨f,s,hf,(on_omega M s).mpr ?_,fun i hi => ?_⟩
  · have a : (fun i : N M => read M s i.v) = fun i => (r i).v := funext (seq_read hs)
    rw [a]
    exact hs
  · rw [seq_read hs ⟨i,hi⟩]
    exact hr ⟨i,hi⟩

def decode (M : Model.{u}) (Dm C t s i : M.obj) :=
  pick M.empty fun x => M.mem x (read M t i) ∧
    read M s i = code M (read M Dm i) (read M C i) x

theorem decodeV (Dm C t s : M.obj) {i : Γ → M.obj} (h : V A i) :
    V A (fun a => decode M Dm C t s (i a)) := by
  unfold decode
  apply V.pick (V.const _)
  repeat' first | with_reducible apply codeV | fo1

theorem decode_spec {X E Dm C I t s i : M.obj} (e : Family M X E)
    (d : Presented M X Dm C) (u : M.sub I M.omega) (ht : M.mem t (Q M X E I))
    (hi : M.mem i I) (h : M.mem (read M s i) (row M Dm C I t i)) :
    M.mem (decode M Dm C t s i) (read M X i) ∧
    fiber M (read M X i) (read M E i) (decode M Dm C t s i) = read M t i := by
  obtain ⟨a,ha,he⟩ := ((mem_Q _ _ _ _ _).mp ht).2 i hi
  have k (y) (hy : M.mem y (read M t i)) :
      M.mem y (read M X i) ∧ M.atPair (read M E i) a y := by
    rwa [he,mem_fiber] at hy
  rcases ((mem_row _ _ _ _ _ _ _).mp h).2 with ⟨_,x,hx,hcode⟩|⟨hn,_⟩
  · have unique : decode M Dm C t s i = x := by
      unfold decode
      apply pick_spec (h:=⟨hx,hcode⟩)
      intro y hy
      exact code_injective (d.2.2 i (u i hi)) (k y hy.1).1 (k x hx).1
        (hy.2.symm.trans hcode)
    rw [unique,he]
    exact ⟨(k x hx).1,((fiber_eq (e.2.2 i (u i hi)) ha (k x hx).1).mpr (k x hx).2).symm⟩
  · exact (hn hi).elim

/-- The initial array for arbitrary internal index sets inside omega,
including the full product and any internal finite prefix or block. -/
theorem q_onto {X E Dm C I : M.obj} (ad : AD M) (e : Family M X E)
    (d : Presented M X Dm C) (u : M.sub I M.omega) (t : M.obj)
    (ht : M.mem t (Q M X E I)) :
    ∃ x, M.mem x (Part M X I) ∧ q M X E I x = t := by
  obtain ⟨f,s,hf,_,hs⟩ := chosen_codes ad e u ht Dm C
  have b := tab_spec I (decodeV Dm C t s (V.root M))
  let x := tab M I (decode M Dm C t s)
  have hx (i) (hi : M.mem i I) :
      M.mem (read M x i) (read M X i) ∧
        fiber M (read M X i) (read M E i) (read M x i) = read M t i := by
    have h := hs i (u i hi)
    rw [seq_read hf ⟨i,u i hi⟩] at h
    unfold x
    rw [b.2 i hi]
    exact decode_spec e d u ht hi h
  have r := q_spec M X E I x
  exact ⟨x,(mem_part _ _ _ _).mpr ⟨b.1,fun i hi => (hx i hi).1⟩,
    On.ext r.1 ((mem_Q _ _ _ _ _).mp ht).1 fun i hi => (r.2 i hi).trans (hx i hi).2⟩

/-- A single internal graph of the canonical projection, with the full
internal quotient product as its image. Surjectivity provides no section. -/
theorem projection_onto {X E Dm C I : M.obj} (ad : AD M) (e : Family M X E)
    (d : Presented M X Dm C) (u : M.sub I M.omega) :
    ∃ F, On M (Part M X I) F ∧
      (∀ x, M.mem x (Part M X I) → read M F x = q M X E I x) ∧
      ∀ t, M.mem t (Q M X E I) ↔ ∃ x, M.mem x (Part M X I) ∧ read M F x = t := by
  have b := tab_spec (Part M X I) (qV (V.const X) (V.const E) (V.const I) (V.root M))
  refine ⟨_,b.1,b.2,fun t => ⟨?_,?_⟩⟩
  · intro ht
    obtain ⟨x,hx,rfl⟩ := q_onto ad e d u t ht
    exact ⟨x,hx,b.2 x hx⟩
  · rintro ⟨x,hx,rfl⟩
    rw [b.2 x hx]
    exact q_mem hx

end IU8101.FO
