import IU324Carrier
open IU16410 IU823FO Classical
open CE321 hiding space above
open IU322.Internal (hat space injection mem_hat mem_space roster_small roster_large)
noncomputable section
namespace IU324AD
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c x y z g F G J : M.obj} {f h : Γ → M.obj}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

variable {n w v e l t i S₀ S₁ T u : M.obj} {m k r : N M}

/-- A bound for all colorings, with a genuine injective self-map
whose image lies in the originally prescribed image. -/
def Achievable (M : Model.{u}) (t : M.obj) (m b : N M) :=
  ∀ c, Coloring M m.v c → ∃ f, injection M f (space M) (space M) ∧
    M.sub (push M f (space M)) (push M t (space M)) ∧ Bounded M m.v (push M f (space M)) c b.v

theorem achieve (ad : AD M) (ht : injection M t (space M) (space M))
    (pos : (0 : N M) < m) (R : Maximum M m r) : Achievable M t m r := by
  intro c hc
  let I := IU322.Internal.oneIndex M
  let arity := IU311Internal.unary M m.v
  let F := IU311Internal.unary M c
  have rank (i) (hi : M.mem i I) : ar M arity i = m := by
    unfold ar arity
    rw [(IU322.Internal.unary_spec M m.v).2 i hi,asN_v]
  have cnt : Family M I arity F := by
    intro i hi
    rw [rank i hi,(IU322.Internal.unary_spec M c).2 i hi]
    exact (countable_iff _ _).mpr hc.2
  obtain ⟨_,f,_,hf,_,sub,bnd⟩ := prescribed_upper ad (natWell (1 : N M)) cnt ht
  have hi : M.mem M.empty I := (IU322.Internal.mem_one M _).mpr rfl
  have h := bnd M.empty hi
  rw [rank _ hi,(IU322.Internal.unary_spec M c).2 _ hi] at h
  exact ⟨f,hf,sub,h pos r R⟩

theorem optimal (ad : AD M) (ht : injection M t (space M) (space M))
    (pos : (0 : N M) < m) (R : Maximum M m r) (b : N M) :
    Achievable M t m b ↔ r ≤ b := by
  constructor
  · intro h
    obtain ⟨f,hf,_,k⟩ := h _ (witness_coloring pos)
    exact (sharp_iff ad hf ((maximum_iff _ _).mp R) b).mp
      ((witness_bounded (copy_sub hf)).mp k)
  · intro le c hc
    obtain ⟨f,hf,sub,k⟩ := achieve ad ht pos R _ hc
    exact ⟨f,hf,sub,fun y => (k y).comp (inclusion (num_sub le))⟩

def InjectiveOn (M : Model.{u}) (n S₀ c : M.obj) :=
  ∀ a b, M.sub a S₀ → M.sub b S₀ → Size M n a → Size M n b →
    read M c a = read M c b → a = b

theorem rainbow_iff (n S₀ c : M.obj) :
    InjectiveOn M n S₀ c ↔ Bounded M n S₀ c (1 : N M).v := by
  constructor
  · intro h y
    refine mkEmb (V.const M.empty) (fun _ _ => (IU322.Internal.mem_one M _).mpr rfl) ?_
    intro a b ha hb _
    obtain ⟨sa,za,ea⟩ := (fiber_iff _ _ _ _ _).mp ha
    obtain ⟨sb,zb,eb⟩ := (fiber_iff _ _ _ _ _).mp hb
    exact h a b sa sb za zb (ea.trans eb.symm)
  · intro h a b sa sb za zb eq
    obtain ⟨f,_,r,di⟩ := h (read M c b)
    have x := (fiber_iff _ _ _ _ _).mpr ⟨sa,za,eq⟩
    have z := (fiber_iff _ S₀ c (read M c b) b).mpr ⟨sb,zb,rfl⟩
    exact di _ _ x z (((IU322.Internal.mem_one M _).mp (r _ x)).trans
      ((IU322.Internal.mem_one M _).mp (r _ z)).symm)

def Rainbow (M : Model.{u}) (m : N M) :=
  ∀ c, Coloring M m.v c → ∃ f, injection M f (space M) (space M) ∧
    InjectiveOn M m.v (push M f (space M)) c

theorem rainbow (ad : AD M) (pos : (0 : N M) < m) (R : Maximum M m 1) : Rainbow M m := by
  obtain ⟨t,ht,_⟩ := push_id (space M)
  intro c hc
  obtain ⟨f,hf,_,k⟩ := achieve ad ht pos R _ hc
  exact ⟨f,hf,(rainbow_iff _ _ _).mpr k⟩

def Four (M : Model.{u}) :=
  let n := (num M 4).v
  let c := witness M n
  Coloring M n c ∧ Bounded M n (space M) c n ∧
    ∀ t, injection M t (space M) (space M) →
      (∃ y, Size M n (fiberSet M n (push M t (space M)) c y)) ∧
      ¬ InjectiveOn M n (push M t (space M)) c

theorem four (ad : AD M) : Four M := by
  have pos : (0 : N M) < num M 4 := llt (zle (num M 3)) (next _)
  have R := (maximum_iff _ _).mp (initial M).2.2.2.1
  refine ⟨witness_coloring pos,(witness_bounded (subrefl _)).mpr (fixed_bound pos R),
    fun t ht => ⟨?_,fun h => ?_⟩⟩
  · obtain ⟨y,k⟩ := sharp ad ht R
    exact ⟨y,by rw [witness_fiber (copy_sub ht)]; exact k⟩
  · have le := (sharp_iff ad ht R 1).mp
      ((witness_bounded (copy_sub ht)).mp ((rainbow_iff _ _ _).mp h))
    have lt : (1 : N M) < num M 4 := num_le M (show 1 ≤ 3 by decide) |>.elim
      (fun h' => llt (.inl h') (next _)) (fun h' => trans h' (next _))
    exact nlt le lt

/-- Full ZF+AD reading. All ordinals, finite sizes, row families,
injections, color fibers and arithmetic operations refer to M. -/
structure SharpMultiplicities (M : Model.{u}) : Prop where
  formula : ∀ m : N M, 0 < m → ∃! r, Maximum M m r
  exact : ∀ m r : N M, 0 < m → Maximum M m r →
    Coloring M m.v (witness M m.v) ∧
    (∀ a, Domain M m.v a → read M (witness M m.v) a = cl M a) ∧
    Bounded M m.v (space M) (witness M m.v) r.v ∧
    ∀ t, injection M t (space M) (space M) →
      (∃ y, Size M r.v (fiberSet M m.v (push M t (space M)) (witness M m.v) y)) ∧
      ∀ b : N M, (Achievable M t m b ↔ r ≤ b) ∧
        (Bounded M m.v (push M t (space M)) (witness M m.v) b.v ↔ r ≤ b)
  upper : ∀ T ord u F, Well M T ord →
    (∀ i, M.mem i T → Coloring M (ar M u i).v (read M F i)) →
    ∀ t, injection M t (space M) (space M) →
    ∃ e f, injection M e (hat M) (space M) ∧ injection M f (space M) (space M) ∧
      (∀ x, M.mem x (space M) → read M f x = read M t (read M e x)) ∧
      M.sub (push M f (space M)) (push M t (space M)) ∧
      ∀ i, M.mem i T → 0 < ar M u i → ∀ r, Maximum M (ar M u i) r →
        Bounded M (ar M u i).v (push M f (space M)) (read M F i) r.v
  lower : ∀ t, injection M t (space M) (space M) →
    ∃ e l g, Thinning M t e l g ∧ Realized M t g ∧
      ∀ D, Pos M D → M.sub D (hat M) →
        M.mem (meet M D) (hat M) ∧ read M g (meet M D) = meet M (push M g D)
  values : Maximum M (num M 1) (num M 1) ∧ Maximum M (num M 2) (num M 1) ∧
    Maximum M (num M 3) (num M 1) ∧ Maximum M (num M 4) (num M 4) ∧
    Maximum M (num M 5) (num M 11) ∧ Maximum M (num M 6) (num M 55)
  pairs : Rainbow M (num M 2)
  triples : Rainbow M (num M 3)
  quadruples : Four M

theorem sharp_multiplicities_3_2_4 (M : Model.{u}) (ad : AD M) : SharpMultiplicities M := by
  refine ⟨?_,?_,?_,?_,initial M,rainbow ad (llt (zle (num M 1)) (next _)) (initial M).2.1,
    rainbow ad (llt (zle (num M 2)) (next _)) (initial M).2.2.1,four ad⟩
  · intro n pos
    obtain ⟨b,h⟩ := formula_exists pos
    exact ⟨b,(maximum_iff _ _).mpr h,fun r k => ((maximum_iff _ _).mp k).unique h⟩
  · intro n r pos R
    have h := (maximum_iff _ _).mp R
    refine ⟨witness_coloring pos,fun _ => witness_read,
      (witness_bounded (subrefl _)).mpr (fixed_bound pos h),fun t ht => ⟨?_,fun b =>
        ⟨optimal ad ht pos R b,(witness_bounded (copy_sub ht)).trans (sharp_iff ad ht h b)⟩⟩⟩
    obtain ⟨y,s⟩ := sharp ad ht h
    exact ⟨y,by rw [witness_fiber (copy_sub ht)]; exact s⟩
  · intro T ord u F wo fam t ht
    exact prescribed_upper ad wo (F:=F) (u:=u)
      (fun i hi => (countable_iff _ _).mpr (fam i hi).2) ht
  · intro t ht
    obtain ⟨e,l,g,H,k⟩ := prescribed ad ht
    exact ⟨e,l,g,H,k,fun _ p s => ⟨small_meet p s,H.commutes p s⟩⟩

end IU324AD
