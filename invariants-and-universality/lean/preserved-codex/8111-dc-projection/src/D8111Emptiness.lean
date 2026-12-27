import D8111PlayTree

/-! An internal tree criterion for emptiness of each coded counterplay
set. No existence of a winning strategy is assumed or inferred here. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

variable {r : Real M} {f : Fn M}

def joinTrace (p : Plays M) (g : Fn M) := fun i => cp (mixed p i) (g i)
theorem joinTrace_in (p : Plays M) {g : Fn M} (t : Inside g) : Inside (joinTrace p g) :=
  let n := Num.norm (V.root M)
  graph_exists (((FnV.fixed (mixed_in p)).call n).cp ((FnV.fixed t).call n))

theorem accepts_iff (f : Fn M) :
    Accepts r f ↔ pos (rightSeq f) (nilW M) ∧
    Certified (playBasis M) r (decoded (leftSeq f)) (rightSeq f) :=
  and_congr_right fun _ => forall_congr' fun _ => stamp_checks.symm

theorem nonempty_iff (h : Well r) :
    (∃ p : Plays M, eval (playBasis M) r (addr p)) ↔ ∃ f : Fn M, Inside f ∧ Accepts r f := by
  constructor
  · rintro ⟨p,v⟩
    let g := witness (playBasis M) r (addr p)
    have a : leftSeq (joinTrace p g) = mixed p := funext fun _ => lo_cp _ _
    have b : rightSeq (joinTrace p g) = g := funext fun _ => hi_cp _ _
    refine ⟨_,joinTrace_in p (witness_in (playBasis M) r (addr p)),(accepts_iff _).mpr ?_⟩
    change pos (rightSeq (joinTrace p g)) _ ∧ Certified _ _ (decoded (leftSeq (joinTrace p g))) _
    rw [a,b,decode_mix]
    exact ⟨by unfold g; rw [witness_pos _ h]; exact v, certified _ h _⟩
  rintro ⟨f,u,v⟩
  obtain ⟨t,c⟩ := (accepts_iff f).mp v
  rw [cert_unique _ h (right_in u) c,witness_pos _ h] at t
  exact ⟨unmix (left_in u),t⟩

def Search (r : Real M) (a b : N M) := Extends a b ∧ Viable r b
theorem searchD (u : RV A x) (v : Num A i) (w : Num A j) :
    D A (fun z => Search (x z) (i z) (j z)) :=
  (extendsD v w).and (viableD u w)

theorem empty_order (r : Real M) :
    (¬∃ f : Fn M, Inside f ∧ Accepts r f) ↔ InductiveOrder (Search r) := by
  constructor
  · intro h
    apply from_no_run (fun a b => searchD (RV.const _) a b)
    intro g u c
    obtain ⟨f,d,e,v⟩ := growing_limit u (fun i => (c i).1)
    exact h ⟨f,d,accepts_of_limit d fun n =>
      ⟨g (S n),ll (le_of_lt (next _)) (v _),e _,(c n).2⟩⟩
  rintro h ⟨f,u,c⟩
  have t (w : N M) : ¬∃ n, w = tab n f := by
    apply h.induct (P:=fun w => ¬∃ n, w = tab n f) _ _ w
    · unfold Internal
      apply D.neg; apply D.exN
      exact (Num.norm (V.root M)).up.eq ((Num.norm (V.last _)).tab (FnV.fixed u))
    rintro w ih ⟨n,rfl⟩
    have a : Extends (tab n f) (tab (S n) f) :=
      ⟨pre_tab u (le_of_lt (next _)),by rw [lo_tab,lo_tab]; exact next _⟩
    exact ih _ ⟨a,viable_of_accepts u c (own_tab u _)⟩ ⟨_,rfl⟩
  exact t _ ⟨0,rfl⟩

def CounterCode (W : M.obj) (side : Prop) (s : Fn M) (r : Real M) :=
  Well r ∧ ∀ p : Plays M, counter W side s p ↔ eval (playBasis M) r (addr p)
theorem code_available (dc : DC M) {W : M.obj} (b : (plays M).Borel (WinSet M W))
    (side : Prop) {s : Fn M} (u : Inside s) : ∃ r, CounterCode W side s r :=
  (coded_iff_evaluation _ _).mpr (counter_code dc b side u)

theorem emptiness_iff {W : M.obj} {side : Prop} {s : Fn M} (d : CounterCode W side s r) :
    (∀ p, ¬counter W side s p) ↔ InductiveOrder (Search r) := by
  rw [← empty_order,← nonempty_iff d.1]
  exact ⟨fun h ⟨p,t⟩ => h p ((d.2 p).mpr t),fun h p t => h ⟨p,(d.2 p).mp t⟩⟩

theorem strategy_iff (dc : DC M) {W : M.obj} (b : (plays M).Borel (WinSet M W))
    (side : Prop) :
    Wins M W side ↔ ∃ s : Fn M, Inside s ∧ ∃ r, CounterCode W side s r ∧ InductiveOrder (Search r) := by
  rw [wins_iff_empty]
  constructor
  · rintro ⟨s,u,h⟩
    obtain ⟨r,d⟩ := code_available dc b side u
    exact ⟨s,u,r,d,(emptiness_iff d).mp h⟩
  rintro ⟨s,u,r,d,e⟩
  exact ⟨s,u,(emptiness_iff d).mpr e⟩

end IU8111DC
