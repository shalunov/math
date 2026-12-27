import CEStamp
open IU16410 IU823FO Classical
noncomputable section
namespace CE321.Bridge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

variable {U e lft : M.obj}
theorem constantTest (s : Sigma M U) (P : Prop) : Test M U (fun _ => P) := by
  by_cases h : P
  · exact ((noTest s).neg s).congr fun _ _ => iff_of_true id h
  exact (noTest s).congr fun _ _ => iff_of_false id h

theorem writeBasic (s : Sigma M U) (k i : N M) (j : Option (N M)) :
    Test M U (fun x => basic M i j (writer k x)) := by
  cases j with
  | none =>
    apply (noTest s).congr
    intro x _
    change False ↔ read M (writer k x) i.v = blank M
    rw [write_at]; exact iff_of_false id fun t => real_blank M
      (show M.sub (blank M) M.omega from t ▸ stamp_real _ _)
  | some j =>
    rcases casesN i with rfl|⟨i,rfl⟩
    · exact (constantTest s (M.mem j.v (stamp k (blank M)))).congr fun x _ =>
        by rw [basic,write_zero,and_iff_right (stamp_real _ _)]
    have eq (x) : basic M (S i) (some j) (writer k x) ↔
        IU311Internal.Digit M (strip k (read M x i.v)) (lo j) (hi j) := by
      rw [basic,write_next,and_iff_right (stamp_real _ _)]
      unfold stamp IU311Internal.padReal IU311Internal.Digit
      rw [IU311Internal.mem_cut _ (by pf),and_iff_right j.ok,asN_v]
    by_cases a : (lo j).v = M.empty
    · apply (digitTest s i (hi j)).congr
      intro x _; rw [eq]; unfold IU311Internal.Digit; rw [strip_read,ite_eq_left a]
    apply (constantTest s (IU311Internal.Digit M (strip k (blank M)) (lo j) (hi j))).congr
    intro x _; rw [eq]; unfold IU311Internal.Digit; rw [strip_read,strip_read,ite_eq_right a,ite_eq_right a]

def pushed (U : M.obj) (k : N M) := cut M (M.power (tapes M))
  fun a => Test M U (fun x => M.mem (writer k x) a)
theorem inPush (k : N M) (a : M.obj) : M.mem a (pushed U k) ↔
    M.sub a (tapes M) ∧ Test M U (fun x => M.mem (writer k x) a) := by
  unfold pushed Test Tape
  rw [mem_cut _ (by repeat' first | pstep | with_reducible apply vwriter),M.power_spec]
theorem pushSigma (s : Sigma M U) (k : N M) : Sigma M (pushed U k) := by
  refine ⟨fun a h => (M.power_spec _ _).mpr ((inPush _ _).mp h).1,?_,?_,?_,?_⟩
  · exact (inPush _ _).mpr ⟨emsub _,(noTest s).congr fun _ _ => iff_of_false id (M.empty_spec _)⟩
  · intro a ha
    obtain ⟨b,hb⟩ := sep (tapes M) (p:=fun x => ¬ M.mem x a) (by pf)
    refine ⟨b,(inPush _ _).mpr ⟨fun _ h => ((hb _).mp h).1,?_⟩,fun x => by rw [hb,mem_tapes]⟩
    exact (((inPush _ _).mp ha).2.neg s).congr fun x _ =>
      by rw [hb,mem_tapes,and_iff_right (writer_tape _ _)]
  · intro f hf
    obtain ⟨b,hb⟩ := sep (tapes M) (p:=fun x => ∃ i : N M, M.mem x (read M f i.v)) (by pf)
    have v (x) : M.mem x b ↔ ∃ i : N M, M.mem x (read M f i.v) := by
      rw [hb]; exact ⟨And.right,fun h => ⟨by
        obtain ⟨i,hi⟩ := h; exact ((inPush _ _).mp (hf i)).1 _ hi,h⟩⟩
    refine ⟨b,(inPush _ _).mpr ⟨fun _ h => ((hb _).mp h).1,?_⟩,v⟩
    apply Test.congr (p:=fun x => ∃ i : N M, M.mem (writer k x) (read M f i.v)) _ (fun _ _ => (v _).symm)
    apply exTest s
    · repeat' first | pstep | with_reducible apply vwriter
    exact fun i => ((inPush _ _).mp (hf i)).2
  intro i j
  obtain ⟨a,h,t⟩ := s.2.2.2.2 i j
  refine ⟨a,(inPush _ _).mpr ⟨(M.power_spec _ _).mp (s.1 _ h),?_⟩,t⟩
  exact (writeBasic s k i j).congr fun x _ => by rw [t,and_iff_right (writer_tape _ _)]

def pre (e : M.obj) (k : N M) := graph M (IU311Internal.SetsH M) fun x => read M e (attach k x)
theorem read_pre (e : M.obj) (k : N M) (h : Listed M a) :
    read M (pre e k) a = read M e (attach k a) :=
  read_graph (by apply V.rd (V.const _); apply vattach <;> pf)
    ((IU311Internal.mem_setsH _ _).mpr ((listed _).mpr h))

theorem preBorel (h : BorelLift M e lft) (k : N M) : ∃ g, BorelLift M (pre e k) g := by
  let f := fun x => read M lft (writer k x)
  have v : V (base M) f := by unfold f; apply V.rd (V.const _); apply vwriter <;> pf
  let g := graph M (tapes M) f
  have ev (x) (t : Tape M x) : read M g x = read M lft (writer k x) :=
    read_graph v ((mem_tapes _).mpr t)
  refine ⟨g,?_,?_⟩
  · intro x a n; rw [ev _ n.1,read_pre _ _ (names_listed n)]; exact h.1 _ _ (write_name k n)
  intro U s i j
  obtain ⟨a,t,u⟩ := h.2 _ (pushSigma s k) i j
  apply ((inPush _ _).mp t).2.congr
  intro x hx; rw [ev _ hx,u,and_iff_right (writer_tape _ _)]

end CE321.Bridge
