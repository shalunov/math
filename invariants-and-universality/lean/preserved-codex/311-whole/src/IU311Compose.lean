import IU311CellPool
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000


variable {g h p : M.obj}

theorem shrinkPrefix {l m : N M} {q : M.obj} (hm : m ≤ l)
    (hp : Prefix M l p q) : Prefix M m p q :=
  fun _ _ a b => hp _ _ (tll a hm) (tll b hm)

theorem stream_agreement (bg : Bank M g) (cg : PoolContinuous M g)
    (hp : Pad M p) (i n : N M) :
    ∃ m, ∀ q, Pad M q → Prefix M m p q →
      ∀ j, j < n → (Digit M (stream M g p) i j ↔ Digit M (stream M g q) i j) := by
  obtain ⟨l,hl⟩ := cg _ (decode_fin p (lo i)) (lo (hi i)) (hi (hi i)) n
  obtain ⟨m,hm,hw⟩ := channel (w:=lo i) l
  refine ⟨m,fun q hq eq j hj => ?_⟩
  have near := hl _ (decode_fin q _) (cover_from_prefix hq hm hw eq)
    (cover_from_prefix hp hm hw (fun _ _ a b => (eq _ _ a b).symm))
  have hreal (x) : M.mem (read M (stream M g x) i.v) (Cantor M) := by
    rw [(stream_spec _ _).2]
    exact bg.real _ (decode_fin _ _) _ _
  rcases casesN j with rfl|⟨k,rfl⟩
  · exact ⟨fun _ => ⟨real_not_blank (hreal q),.inl rfl⟩,
      fun _ => ⟨real_not_blank (hreal p),.inl rfl⟩⟩
  rw [digit_bit _ _ _ (hreal p),digit_bit _ _ _ (hreal q),(stream_spec _ _).2,(stream_spec _ _).2]
  exact near k (trans (next _) hj)

theorem stream_prefix (bg : Bank M g) (cg : PoolContinuous M g)
    (hp : Pad M p) (n : N M) :
    ∃ m, ∀ q, Pad M q → Prefix M m p q → Prefix M n (stream M g p) (stream M g q) := by
  let goal := fun t : N M => ∃ m, ∀ q, Pad M q → Prefix M m p q →
    ∀ i j : N M, i < t → j < n →
      (Digit M (stream M g p) i j ↔ Digit M (stream M g q) i j)
  change goal n
  apply D.ind (r:=goal) _ _ _ n
  · unfold goal Prefix Digit
    repeat' first | with_reducible apply vStream | step311
  · exact ⟨0,fun _ _ _ i _ hi => (lt0 i hi).elim⟩
  rintro i ⟨m,ih⟩
  obtain ⟨l,hl⟩ := stream_agreement bg cg hp i n
  obtain ⟨b,mb,lb⟩ : ∃ b, m ≤ b ∧ l ≤ b := by
    rcases split_lt m l with e|e
    · exact ⟨_,le_of_lt e,refl _⟩
    · exact ⟨_,refl _,e⟩
  refine ⟨b,fun q hq hh k j hk hj => ?_⟩
  rcases ltS.mp hk with rfl|a
  · exact hl _ hq (shrinkPrefix lb hh) _ hj
  · exact ih _ hq (shrinkPrefix mb hh) _ _ a hj

def twice (M : Model.{u}) (g h : M.obj) :=
  tab M (SetsH M) fun s => read M (build M g) (read M (build M h) s)
def streamTwice (M : Model.{u}) (g h p : M.obj) := stream M g (stream M h p)
def liftTwice (M : Model.{u}) (g h : M.obj) := tab M (Pads M) (streamTwice M g h)
def leafTwice (M : Model.{u}) (g h : M.obj) (k : N M) :=
  cut M (Pads M) fun p => Digit M (streamTwice M g h p) (lo k) (hi k)

theorem twice_spec (g h : M.obj) :
    On M (SetsH M) (twice M g h) ∧ ∀ s, Xh M s →
      read M (twice M g h) s = read M (build M g) (read M (build M h) s) := by
  have t := tab_spec (SetsH M) (f:=fun s => read M (build M g) (read M (build M h) s)) (by obj311)
  exact ⟨t.1,fun _ hs => t.2 _ ((mem_setsH _ _).mpr hs)⟩

theorem leafTwice_iff (g h p : M.obj) (k : N M) :
    M.mem p (leafTwice M g h k) ↔ M.mem p (Pads M) ∧
      Digit M (streamTwice M g h p) (lo k) (hi k) := by
  unfold leafTwice Digit streamTwice
  exact mem_cut _ (by repeat' first | with_reducible apply vStream | step311) _

theorem leafTwice_open (bg : Bank M g) (cg : PoolContinuous M g)
    (bh : Bank M h) (ch : PoolContinuous M h) (k : N M) : OpenPads M (leafTwice M g h k) := by
  refine ⟨fun _ he => ((leafTwice_iff _ _ _ _).mp he).1,fun p he => ?_⟩
  obtain ⟨hp,d⟩ := (leafTwice_iff _ _ _ _).mp he
  obtain ⟨l,hl⟩ := digit_open bg cg (lo k) (hi k) (stream_range bh p).1 d
  obtain ⟨m,hm⟩ := stream_prefix bh ch ((mem_pads _ _).mp hp) l
  exact ⟨m,fun q hq eq => (leafTwice_iff _ _ _ _).mpr
    ⟨(mem_pads _ _).mpr hq,hl _ (stream_range bh q).1 (hm _ hq eq)⟩⟩

theorem twice_borel (bg : Bank M g) (cg : PoolContinuous M g)
    (bh : Bank M h) (ch : PoolContinuous M h) :
    BorelLift M (twice M g h) (liftTwice M g h) := by
  have l := tab_spec (Pads M) (f:=streamTwice M g h)
    (by unfold streamTwice; repeat' first | with_reducible apply vStream | step311)
  obtain ⟨r,hr,_,_,er⟩ := roots_inside M
  obtain ⟨z,hz,ez⟩ := map_exists M.omega (V.const M.empty)
  obtain ⟨b,hb,eb⟩ := map_exists M.omega (f:=fun i => leafTwice M g h (asN M i))
    (by unfold leafTwice streamTwice Digit; repeat' first | with_reducible apply vStream | step311)
  refine ⟨l.1,fun p hp => ?_,z,b,z,z,r,hz,hz,hr,hz,hb,fun i => ?_,fun i j => ?_⟩
  · have hs : Xh M (rangeOf M p) := ⟨p,hp,ranges_spec _ _⟩
    have eq : read M (build M h) (rangeOf M p) = rangeOf M (stream M h p) := by
      rw [(build_spec _).2 _ hs]
      exact M.ext _ _ (fun x => ((stream_range bh p).2 x).trans (ranges_spec _ _ _).symm)
    rw [liftTwice,l.2 _ ((mem_pads _ _).mpr hp),(twice_spec _ _).2 _ hs,
      (build_spec _).2 _ (build_X bh hs).1,eq]
    exact stream_range bg _
  · rw [ez _ i.ok,eb _ i.ok,asN_v]
    have h' := leafTwice_open bg cg bh ch i
    exact ⟨(family_empty M (Xh M)).1,h'.1,.inl ⟨rfl,h'⟩⟩
  · refine ⟨cp i j,er _,fun p hp => ?_⟩
    rw [liftTwice,l.2 _ ((mem_pads _ _).mpr hp),eb _ (cp i j).ok,asN_v,leafTwice_iff,
      and_iff_right ((mem_pads _ _).mpr hp),lo_cp,hi_cp]


variable {n t : M.obj}

theorem act_twice (g h : M.obj) (ht : Vector M n t) :
    act M (twice M g h) n t = act M (build M g) n (act M (build M h) n t) := by
  apply On.ext (act_spec _ _ _).1 (act_spec _ _ _).1
  intro i hi
  rw [(act_spec _ _ _).2 i hi,(act_spec _ _ _).2 i hi,(act_spec _ _ _).2 i hi,
    (twice_spec _ _).2 _ (ht.2 i hi)]

theorem act_vector (bh : Bank M h) (ht : Vector M n t) :
    Vector M n (act M (build M h) n t) := by
  refine ⟨(act_spec _ _ _).1,fun i hi => ?_⟩
  rw [(act_spec _ _ _).2 _ hi]
  exact (build_X bh (ht.2 i hi)).1

theorem act_distinct (bh : Bank M h) (ht : Vector M n t) (it : Injects M n t) :
    Injects M n (act M (build M h) n t) := by
  intro i j hi hj e
  rw [(act_spec _ _ _).2 _ hi,(act_spec _ _ _).2 _ hj] at e
  exact it _ _ hi hj (build_injective bh _ _ ((mem_setsH _ _).mpr (ht.2 i hi))
    ((mem_setsH _ _).mpr (ht.2 j hj)) e)

theorem twice_copy (bg : Bank M g) (cg : PoolContinuous M g)
    (bh : Bank M h) (ch : PoolContinuous M h) :
    Copy M (twice M g h) (liftTwice M g h) := by
  refine ⟨(twice_spec _ _).1,?_,?_,twice_borel bg cg bh ch,?_⟩
  · intro s t hs ht eq
    have xs := (mem_setsH _ _).mp hs
    have xt := (mem_setsH _ _).mp ht
    rw [(twice_spec _ _).2 _ xs,(twice_spec _ _).2 _ xt] at eq
    exact build_injective bh _ _ hs ht (build_injective bg _ _
      ((mem_setsH _ _).mpr (build_X bh xs).1) ((mem_setsH _ _).mpr (build_X bh xt).1) eq)
  · intro s hs
    rw [(twice_spec _ _).2 _ hs]
    exact build_X bg (build_X bh hs).1
  · intro n t _ ht c
    rw [act_twice _ _ ht]
    exact (shape_preserved bh ht c).trans (shape_preserved bg (act_vector bh ht) c)

theorem twice_ordinal {J len O : M.obj} (bh : Bank M h)
    (ans : OrdinalAnswers M J len O (build M g)) : OrdinalAnswers M J len O (twice M g h) := by
  intro j hj t v ht hv it iv eq
  rw [act_twice _ _ ht,act_twice _ _ hv]
  exact ans _ hj _ _ (act_vector bh ht) (act_vector bh hv)
    (act_distinct bh ht it) (act_distinct bh hv iv) (fun c =>
      (shape_preserved bh ht c).symm.trans ((eq c).trans (shape_preserved bh hv c)))

end IU311Internal
