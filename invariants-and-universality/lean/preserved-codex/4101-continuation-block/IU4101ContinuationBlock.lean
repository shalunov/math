import IU4101ContinuationStep
import IU4101LateSlotsFresh
import IU4102InternalBanks

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101PhysicalFreeze IU4101FreezeRoster IU4101FrozenAncestors
open IU4101SingleMatching IU4101SingleTreeDock IU4101FiniteTreeExtension IU4101TemporaryTreeCompletion
open IU4101ClosedPathFreeze IU4101LateSlotsFresh IU4101ContinuationStep IU4101OrderedNumericWords
open IU4102.Native Classical
noncomputable section
namespace IU4101ContinuationBlock
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 140000000
set_option maxRecDepth 25000

def pair (P : RawPlan M) (L W x y : M.obj) (r c j : N M) :=
  cp (slot P L W r x (plus c j)) (slot P L W r y (plus c j))

theorem pair_code (P : RawPlan M) (L W : M.obj)
    {x y : Γ → M.obj} {r c j : Γ → N M} (dx : V A x) (dy : V A y)
    (dr : Num A r) (dc : Num A c) (dj : Num A j) :
    Num A (fun t => pair P L W (x t) (y t) (r t) (c t) (j t)) :=
  (slot_code P L W dr dx (dc.add dj)).cp (slot_code P L W dr dy (dc.add dj))

def extend (P : RawPlan M) (L W x y : M.obj) (w r c n : N M) :=
  append w (tab n (pair P L W x y r c))

theorem extend_code (P : RawPlan M) (L W x y : M.obj) (w r c : N M)
    {n : Γ → N M} (dn : Num A n) : Num A (fun t => extend P L W x y w r c (n t)) :=
  append_code (Num.const w) (dn.tab (show FnV A (fun _ j => pair P L W x y r c j) from
    pair_code P L W (V.const x) (V.const y) (Num.const r) (Num.const c) (Num.norm (V.last A))))

theorem extend_read (P : RawPlan M) (L W x y : M.obj) (w r c n i j : N M) :
    Meets (extend P L W x y w r c n) i j ↔
      Meets w i j ∨ ∃ k : N M, k < n ∧ slot P L W r x (plus c k) = i ∧ slot P L W r y (plus c k) = j := by
  have ln : lo (tab n (pair P L W x y r c)) = n := lo_tab _ _
  have rd (k : N M) (h : k < n) : look (tab n (pair P L W x y r c)) k = pair P L W x y r c k :=
    look_tab (graph_exists (pair_code P L W (V.const x) (V.const y) (Num.const r) (Num.const c)
      (Num.norm (V.root M)))) h
  refine append_meets_iff.trans (or_congr Iff.rfl ⟨?_,?_⟩)
  · rintro ⟨k,kn,eq⟩
    have h := ln ▸ kn
    have e := (rd k h).symm.trans eq
    exact ⟨k,h,(cp_inj e).1,(cp_inj e).2⟩
  · rintro ⟨k,kn,e,f⟩
    refine ⟨k,ln.symm ▸ kn,?_⟩
    rw [rd k kn,pair,e,f]

theorem all_earlier_matched {P : RawPlan M} {L W x y : M.obj} {w r c n : N M}
    (earlier : ∀ j : N M, j < c → Meets w (slot P L W r x j) (slot P L W r y j))
    (j : N M) (jn : j < plus c n) :
    Meets (extend P L W x y w r c n) (slot P L W r x j) (slot P L W r y j) := by
  rcases split_sum c n j jn with lt|⟨i,ii,rfl⟩
  · exact (extend_read P L W x y w r c n _ _).mpr (.inl (earlier j lt))
  · exact (extend_read P L W x y w r c n _ _).mpr (.inr ⟨i,ii,rfl,rfl⟩)

theorem extend_target_closed {P : RawPlan M} {L W x y : M.obj}
    (trees : AddressTrees M.omega P.a L W)
    {w r c n : N M} (closed : TargetClosed P L W w)
    (ar : active P r) (lr : IU4102.lim (rank P.I r)) (gy : IU4103.maps y M.omega M.omega)
    (earlier : ∀ j : N M, j < c → Meets w (slot P L W r x j) (slot P L W r y j)) :
    TargetClosed P L W (extend P L W x y w r c n) := by
  intro i j ij a aa ai u ua i' h b ah uh desc
  rcases (extend_read P L W x y w r c n i j).mp ij with o|⟨k,kn,left,right⟩
  · obtain ⟨p,pb⟩ := closed i j o a aa ai u ua i' h b ah uh desc
    exact ⟨p,(extend_read P L W x y w r c n _ _).mpr (.inl pb)⟩
  · have e := (active_read ai).1
    rw [← left] at e
    have same : lo (slot P L W r x (plus c k)) = lo (slot P L W r y (plus c k)) := by
      simp only [slot,lo_cp]
    rw [← right,← e,same] at desc
    obtain ⟨small,eb⟩ := target_ancestor_slot trees ar lr gy (plus c k) ua ah uh desc
    have ib : i' < plus c n := llt small (strictR c kn)
    exact ⟨_,eb ▸ all_earlier_matched earlier i' ib⟩

theorem no_next_conflict {P : RawPlan M} {L W x y : M.obj}
    (trees : AddressTrees M.omega P.a L W)
    {w r c n : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r))
    (gx : IU4103.maps x M.omega M.omega) (gy : IU4103.maps y M.omega M.omega)
    (fresh : ∀ j : N M, c ≤ j → ¬ SourceUsed w (slot P L W r x j) ∧ ¬ TargetUsed w (slot P L W r y j)) :
    ¬ SourceUsed (extend P L W x y w r c n) (slot P L W r x (plus c n)) ∧
      ¬ TargetUsed (extend P L W x y w r c n) (slot P L W r y (plus c n)) := by
  constructor
  · rintro ⟨a,ma⟩
    rcases (extend_read P L W x y w r c n _ _).mp ma with o|⟨i,it,e,_⟩
    · exact (fresh _ (leP _ _)).1 ⟨_,o⟩
    · exact ne_of_lt (strictR c it) (overlapping_path_slot_depth trees ar ar lr lr gx gx e)
  · rintro ⟨a,ma⟩
    rcases (extend_read P L W x y w r c n _ _).mp ma with o|⟨i,it,_,e⟩
    · exact (fresh _ (leP _ _)).2 ⟨_,o⟩
    · exact ne_of_lt (strictR c it) (overlapping_path_slot_depth trees ar ar lr lr gy gy e)

theorem closed_from_action {P : RawPlan M} {L W U x y : M.obj}
    (trees : AddressTrees M.omega P.a L W) {w r c n : N M}
    (old : ClosedShape P L W w) (ar : active P r) (lr : IU4102.lim (rank P.I r))
    (gy : IU4103.maps y M.omega M.omega)
    (earlier : ∀ j : N M, j < c → Meets w (slot P L W r x j) (slot P L W r y j))
    (act : TreeAction M.omega P.a L W U) (com : Completes P.a P.I U (extend P L W x y w r c n)) :
    ClosedShape P L W (extend P L W x y w r c n) := by
  have tags : ∀ i j : N M, Meets (extend P L W x y w r c n) i j → SameRank i j ∧ active P (lo i) := by
    intro i j h
    rcases (extend_read P L W x y w r c n _ _).mp h with e|⟨k,_,a,b⟩
    · exact ⟨old.1.2.1 _ _ e,old.2.2 _ _ e⟩
    · subst i; subst j
      exact ⟨by simp only [SameRank,slot,lo_cp],active_slot trees ar lr x _⟩
  have rel : Respects P U (extend P L W x y w r c n) := by
    intro i j h
    obtain ⟨same,ai⟩ := tags i j h
    exact ⟨same,com i j h _ (active_mem ai) ai⟩
  obtain ⟨inj,parents⟩ := respects_coherence act rel
  exact ⟨⟨inj,fun i j h => (tags i j h).1,parents⟩,extend_target_closed trees old.2.1 ar lr gy earlier,
    fun i j h => (tags i j h).2⟩

/-- The entire requested finite suffix of one old path is matched
in the actual diagram, with no new whole-path action supplied.
The induction works over internal omega, with a first-order
certificate for genuine completion at each finite stage. -/
theorem actual_continuation_block {P : RawPlan M} {L W U x y : M.obj}
    (trees : AddressTrees M.omega P.a L W) (act : TreeAction M.omega P.a L W U)
    {w r c : N M} (old : ClosedShape P L W w) (com : Completes P.a P.I U w)
    (ar : active P r) (lr : IU4102.lim (rank P.I r))
    (gx : IU4103.maps x M.omega M.omega) (gy : IU4103.maps y M.omega M.omega)
    (earlier : ∀ j : N M, j < c → Meets w (slot P L W r x j) (slot P L W r y j))
    (fresh : ∀ j : N M, c ≤ j → ¬ SourceUsed w (slot P L W r x j) ∧ ¬ TargetUsed w (slot P L W r y j))
    (n : N M) :
    let v := extend P L W x y w r c n
    ClosedShape P L W v ∧ ∃ V, TreeAction M.omega P.a L W V ∧ Completes P.a P.I V v := by
  obtain ⟨bank,real⟩ := bankSpace P.H M.omega P.a L W
  let F (m : N M) := ∃ V, M.mem V bank ∧ Completes P.a P.I V (extend P L W x y w r c m)
  have code : IU823FO.D (base M) (fun t => F (asN M t)) := by
    let d := Num.norm (V.root M)
    apply IU823FO.D.ex
    exact ((V.last (base M)).mem (V.const bank)).and
      (completes_code (V.const P.a) (V.const P.I) (V.last (base M)) (extend_code P L W x y w r c d.up))
  have ini : F 0 := by
    refine ⟨U,(real _).mpr act,?_⟩
    intro i j h
    rcases (extend_read P L W x y w r c 0 _ _).mp h with o|⟨k,le,_,_⟩
    · exact com i j o
    · exact (lt0 k le).elim
  have succ (m : N M) (im : F m) : F (S m) := by
    obtain ⟨A,Ai,Ac⟩ := im
    have Aa := (real A).mp Ai
    let z := extend P L W x y w r c m
    have sh := closed_from_action trees old ar lr gy earlier Aa Ac
    obtain ⟨src,tgt⟩ := no_next_conflict trees (n:=m) ar lr gx gy fresh
    obtain ⟨_,_,V,Vact,Vcom⟩ := actual_continuation_step trees Aa sh Ac ar lr gx gy
      (all_earlier_matched earlier) src tgt
    refine ⟨V,(real V).mpr Vact,?_⟩
    intro i j ij
    have match' : Meets (appendPair z (slot P L W r x (plus c m)) (slot P L W r y (plus c m))) i j := by
      apply (meets_append _ _ _ _ _).mpr
      rcases (extend_read P L W x y w r c (S m) i j).mp ij with old|⟨k,km,f,g⟩
      · exact .inl ((extend_read P L W x y w r c m i j).mpr (.inl old))
      · rcases ltS.mp km with rfl|h
        · exact .inr ⟨f.symm,g.symm⟩
        · exact .inl ((extend_read P L W x y w r c m i j).mpr (.inr ⟨k,h,f,g⟩))
    exact Vcom i j match'
  obtain ⟨V,Vb,Vc⟩ := IU823FO.D.ind (r:=F) code ini succ n
  have Va := (real V).mp Vb
  exact ⟨closed_from_action trees old ar lr gy earlier Va Vc,V,Va,Vc⟩

end IU4101ContinuationBlock
