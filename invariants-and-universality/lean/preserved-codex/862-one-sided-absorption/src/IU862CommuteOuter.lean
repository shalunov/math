import IU862CommuteSwap

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4300000
set_option maxRecDepth 6200

/-- The swap has a modulus in the model's own natural numbers. -/
theorem swap_prefix {x y : Real M} {n : N M}
    (h : TapePrefix M (cp 1 n) x y) : TapePrefix M n (SwapTape x) (SwapTape y) := by
  have rowbit (z : Real M) (i j : N M) : bit (IU881.row M z i) j = bit z (cp i j) := by
    have a := unflatten_bit z i j
    rwa [unflatten_read_at,view_eq] at a
  have stay (z : Real M) (i j : N M) :
      bit (SwapTape z) (cp (S (S i)) j) = bit z (cp (S (S i)) j) := by
    rw [← tailTape_paired,← tailTape_paired,swap_tail,tailTape_paired,tailTape_paired]
  suffices ∀ i j : N M, cp i j < n →
      bit (SwapTape x) (cp i j) = bit (SwapTape y) (cp i j) by
    intro k hk
    rw [← cp_undo_internal k] at hk ⊢
    exact this _ _ hk
  intro i j hi
  have l := tll hi (cpR 1 n)
  have k := llt (cpR i j) hi
  rcases casesN i with rfl | ⟨i,rfl⟩
  · rw [← rowbit,← rowbit,swap_head,swap_head,rowbit,rowbit]
    exact h _ (cp_lt (strictR _ k))
  rcases casesN i with rfl | ⟨i,rfl⟩
  · change bit (SwapTape x) (cp 1 j) = bit (SwapTape y) (cp 1 j)
    rw [← rowbit,← rowbit,swap_second,swap_second,rowbit,rowbit]
    exact h _ (cp_lt (llt (monoL j (zle 1)) (strictR _ k)))
  · rw [stay,stay]
    exact h _ l

theorem rvSwapTape {x : Γ → Real M} (dx : RV A x) : RV A (fun t => SwapTape (x t)) :=
  (fnHeadTailInterleave (IU881.rowV dx (Num.const 1))
    (fnHeadTailInterleave (IU881.rowV dx (Num.const 0)) (rvTailTape (rvTailTape dx))).tape).tape

def SwapEvent (M : Model.{u}) (E : M.obj) :=
  collect M fun z => M.mem z (IU882.C M) ∧ M.mem (SwapTape (view M z)).v E

theorem swapEvent_spec (E z : M.obj) :
    M.mem z (SwapEvent M E) ↔ M.mem z (IU882.C M) ∧ M.mem (SwapTape (view M z)).v E :=
  collect_spec _ (sep _ ((rvSwapTape (RV.view (V.root M))).v.mem (V.const E))) _

theorem swapEvent_real (E : M.obj) (x : Real M) :
    M.mem x.v (SwapEvent M E) ↔ M.mem (SwapTape x).v E := by
  rw [swapEvent_spec,view_eq,and_iff_right ((C_spec _).mpr ⟨_,rfl⟩)]

theorem swapEvent_clopen {E : M.obj} (e : InternallyClopen M E) :
    InternallyClopen M (SwapEvent M E) := by
  obtain ⟨n,h⟩ := e.2
  refine ⟨fun _ h' => ((swapEvent_spec _ _).mp h').1,cp 1 n,?_⟩
  intro x y l
  rw [swapEvent_real,swapEvent_real]
  exact h _ _ (swap_prefix l)

theorem swapEvent_open {E : M.obj} (e : ModelOpen M E) :
    ModelOpen M (SwapEvent M E) := by
  refine ⟨fun _ h => ((swapEvent_spec _ _).mp h).1,?_⟩
  intro x hx
  obtain ⟨n,h⟩ := e.2 _ ((swapEvent_real _ _).mp hx)
  exact ⟨cp 1 n,fun y l => (swapEvent_real _ _).mpr (h _ (swap_prefix l))⟩

theorem SwapClopenMass.symm {laws laws' : M.obj} (c : SwapClopenMass M laws laws') :
    SwapClopenMass M laws' laws := by
  intro E F e f a
  exact (c F E f e (fun x => by rw [a,swap_involution])).symm

theorem swap_open_sub {laws laws' E : M.obj}
    {B : M.obj} (μ : CodedRowProbabilities M B laws')
    (c : SwapClopenMass M laws laws') :
    M.sub (CanonicalOpenMass M (ProductClopen M laws) (SwapEvent M E))
      (CanonicalOpenMass M (ProductClopen M laws') E) := by
  intro z hz
  obtain ⟨n,hn⟩ := (open_content_has _ _ _).mp hz
  have e := openTile_clopen (SwapEvent M E) n
  have f := swapEvent_clopen e
  have s : M.sub (SwapEvent M (OpenTile M (SwapEvent M E) n)) E := by
    intro t ht
    obtain ⟨x,rfl⟩ := (C_spec _).mp (f.1 t ht)
    have p := (swapEvent_real _ _).mp
      (openTile_sub _ _ _ ((swapEvent_real _ _).mp ht))
    rwa [swap_involution] at p
  rw [c _ _ e f (fun x => by rw [swapEvent_real,swap_involution])] at hn
  have w := numeric_product_content μ
  exact numeric_open_mono w s _ (by rw [numeric_open_clopen w f]; exact hn)

theorem swap_outer_sub {laws laws' E F B B' : M.obj}
    (μ : CodedRowProbabilities M B laws)
    (ν : CodedRowProbabilities M B' laws')
    (c : SwapClopenMass M laws laws')
    (e : M.sub E (IU882.C M)) (rel : ∀ x : Real M, M.mem x.v E → M.mem (SwapTape x).v F) :
    M.sub (OuterCandidate M (ProductClopen M laws) E)
      (OuterCandidate M (ProductClopen M laws') F) := by
  apply outer_directed_greatest (outer_candidate_mem _ _)
  intro G h
  have above : OpenAbove M E (SwapEvent M G) := by
    refine ⟨swapEvent_open h.1,fun z hz => ?_⟩
    obtain ⟨x,rfl⟩ := (C_spec _).mp (e _ hz)
    exact (swapEvent_real _ _).mpr (h.2 _ (rel x hz))
  exact fun z hz => swap_open_sub ν c _
    (outer_directed_lower (numeric_product_content μ).1 above z hz)

theorem swap_outer {laws laws' E F B B' : M.obj}
    (μ : CodedRowProbabilities M B laws)
    (ν : CodedRowProbabilities M B' laws')
    (c : SwapClopenMass M laws laws')
    (e : M.sub E (IU882.C M)) (f : M.sub F (IU882.C M))
    (rel : ∀ x : Real M, M.mem x.v E ↔ M.mem (SwapTape x).v F) :
    OuterCandidate M (ProductClopen M laws) E =
      OuterCandidate M (ProductClopen M laws') F :=
  M.ext _ _ fun z => ⟨swap_outer_sub μ ν c e (fun x => (rel x).mp) z,
    swap_outer_sub ν μ c.symm f (fun x hx => (rel _).mpr (by rwa [swap_involution])) z⟩

end IU862.Native.Arithmetic
end
