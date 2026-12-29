import RR.ModelTape

/-! Failure of extraction forces an internal finite count excess at every
level of the universal test. The same lower bound works for every selector
whose omissions and ambiguities are thin. No common recovery index across
the positive set is assumed. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Consumer
universe u
variable {M : Model.{u}}
open Classical Computes Listing
set_option maxHeartbeats 2700000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} {i : Γ → N M}
variable {B X Y R r s D E H : Real M} {g a : Real M → Real M} {p q : Op M} {j k : N M}

theorem runD (p : Op M) (v : RV A x) : RV A (fun z => Listing.run p (x z)) :=
  FnV.tape (t:=fun z t => if Hits p (x z) t then 1 else 0)
    (Num.cond (hitsD p v.up (Num.norm (V.last A))) (Num.const _) (Num.const _))

theorem data_stable (B : Real M) (v : Agree r s k) (l : j < k) :
    bit (data B r) j = 1 → bit (data B s) j = 1 := by
  unfold data
  rcases parity j with ⟨t,rfl|rfl⟩
  · rw [ev,(join_spec B _ _).1,(join_spec B _ _).1]
    exact id
  rw [ev,(join_spec B _ _).2,(join_spec B _ _).2,graph_spec,graph_spec]
  rw [v _ (llt (ll (lo_le _) (ll (leP _ _) (.inr (next _)))) l)]
  exact id

theorem shows_open (B : Real M) (w : N M) :
    Overt (fun x => Shows w (data B x)) := by
  intro x h
  obtain ⟨m,b⟩ := finite_bound (f:=look w) (graph_exists (by fw)) (lo w)
  exact ⟨S m,fun _ v i l => data_stable _ v (ltS.mpr (b i l)) (h i l)⟩

theorem hits_open (B : Real M) (p : Op M) (i : N M) :
    Overt (fun x => Hits p (data B x) i) := by
  rintro x ⟨w,a,b⟩
  obtain ⟨m,c⟩ := shows_open B _ x b
  exact ⟨m,fun y l => ⟨w,a,c y l⟩⟩

theorem batch_open (B : Real M) (p : Op M) (i : N M) :
    Overt (fun x => Shows i (Listing.run p (data B x))) := by
  intro x h
  obtain ⟨t,w,d,b⟩ := (batch_iff _ _ _).mp h
  obtain ⟨m,c⟩ := shows_open B _ x b
  exact ⟨m,fun y l => (batch_iff _ _ _).mpr ⟨t,w,d,c y l⟩⟩

def FailedAt (B R : Real M) (q p : Op M) (j : N M) (x : Real M) :=
  ∃ w, Hits (pull q) (data B x) (cp j w) ∧
    Shows (queries w) (Listing.run (readColumn p) (data R x))

theorem failure_code (B R : Real M) (q p : Op M) :
    ∃ H, ∀ j x, OpenAt H j x ↔ FailedAt B R q p j x := by
  apply open_code
  · intro Γ A i x u v
    apply D.exN
    let w := Num.norm (V.last A)
    have d := (FnV.fixed (queriesPC ident (M:=M)).1).call w
    exact (hitsD (pull q) (dataD B v.up) (u.up.cp w)).and
      (showsD d (runD (readColumn p) (dataD R v.up)))
  rintro j x ⟨w,u,v⟩
  obtain ⟨n,h⟩ := ((hits_open B (pull q) (cp j w)).both
    (batch_open R (readColumn p) (queries w))) x ⟨u,v⟩
  exact ⟨n,fun y l => ⟨w,h y l⟩⟩

theorem failed_iff (u : Single p R r) (B : Real M) (q : Op M) (j : N M) :
    FailedAt B R q p j r ↔
      OpenAt (Listing.run (pull q) (data B r)) j (selected p R r) := by
  unfold FailedAt OpenAt
  apply exists_congr
  intro w
  rw [selected_graph u,queries_spec,Mark,← bit_one,listed]

theorem miss_level (v : Recovers g R r) (l : TLe r X) (u : TLe X (g r))
    (h : Single p R r) (d : Listing.run q (data B r) = Listing.graph X)
    (m : ¬FailedAt B R q p j r) :
    TLe (selected p R r) (g r) ∧ MartinLof X (selected p R r) :=
  ⟨selected_le v l u h,((pull_spec d).2.2 _).mpr
    (fun z => m ((failed_iff h _ _ _).mpr (z j)))⟩

theorem thin_level (v : ∀ n, stretch (charge H j n) k ≤ pow n) :
    Thin (OpenAt H j) k := by
  obtain ⟨U,h⟩ := mark_set (fun _ w => Mark H j w)
    (markD (RV.const H) (Num.const _) (Num.norm (V.root M)).hi)
  refine ⟨U,(bound_iff _ _).mpr ?_,fun _ ⟨w,t,c⟩ => ⟨w,(h _ _).mpr t,c⟩⟩
  intro n
  have e : Hit U k n = Hit H j n := by
    funext w
    simp only [Hit,h]
  rw [charge,e]
  exact v n

/-- Use the exact positive set in the contract. A selector can be partial
off its success domain. The exception budget and the test budget each
receive one half of the positive lower bound. -/
theorem from_finite_counts (d : ∀ x, ¬AllOpen E x → TLe x (a x))
    (u : ∀ x, ¬AllOpen E x → TLe (a x) (g x))
    (s : ¬Thin (fun x => ¬AllOpen E x ∧ Recovers g R x) k)
    (v : ∀ x, ¬AllOpen E x → Listing.run q (data B x) = Listing.graph (a x))
    (b : Thin (fun x => ¬Single p R x) (S k))
    (h : ∀ x, OpenAt H j x ↔ FailedAt B R q p j x)
    (cap : ∀ n, stretch (charge H j n) (S k) ≤ pow n) :
    ∃ x r, ¬AllOpen E x ∧ TLe r (g x) ∧ MartinLof (a x) r := by
  apply Classical.byContradiction
  intro bad
  apply s
  apply (b.either (thin_level cap)).sub
  rintro x ⟨l,t⟩
  by_cases w : Single p R x
  · refine .inr ((h x).mpr (not_not.mp (fun e => ?_)))
    exact bad ⟨x,_,l,miss_level t (d x l) (u x l) w (v x l) e⟩
  exact .inl w

/-- A single obstruction bound works for all proposed positive readers,
every column program, all test levels and every exact open code. -/
theorem forced_cost
    (d : ∀ x, ¬AllOpen D x → TLe X (a x) ∧ TLe x (a x))
    (e : ∀ x, ¬AllOpen E x → ¬AllOpen D x)
    (u : ∀ x, ¬AllOpen E x → TLe (a x) (g x) ∧ ¬TLe (g x) (a x))
    (s : Positive (fun x => ¬AllOpen E x ∧ Recovers g R x))
    (bad : ¬∃ x r, ¬AllOpen E x ∧ TLe r (g x) ∧ MartinLof (a x) r) :
    ∃ k, ∀ (B : Real M) (q p : Op M),
      (∀ x, ¬AllOpen D x → Listing.run q (data B x) = Listing.graph (a x)) →
      Thin (fun x => ¬Single p R x) (S k) →
      ∃ H, (∀ j x, OpenAt H j x ↔ FailedAt B R q p j x) ∧
        ∀ j, ∃ n, pow n < stretch (charge H j n) (S k) := by
  obtain ⟨k,t⟩ := s
  refine ⟨k,fun B q p v b => ?_⟩
  obtain ⟨H,h⟩ := failure_code B R q p
  refine ⟨H,h,fun j => ?_⟩
  apply Classical.byContradiction
  intro y
  exact bad (from_finite_counts (a:=a) (fun x l => (d x (e x l)).2)
    (fun x l => (u x l).1) t (fun x l => v x (e x l)) b (h j)
    (fun n => (total _ _).resolve_right (fun m => y ⟨n,m⟩)))

end RR.Internal.Consumer
