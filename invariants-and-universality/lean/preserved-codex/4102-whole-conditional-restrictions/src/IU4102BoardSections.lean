import IU4102BoardAlternative

open IU16410 IU823FO IU4101ADRecoding IU311Internal Classical
noncomputable section
namespace IU4102.Native
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instBoardMem
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
variable {f D G a s t x y z P : M.obj} {m n d j w : N M}

open IU4101AlignedCore

/-- Every sufficiently close finite subboard is in the projected image
of the source word. The original full board need not belong to the image
of a prescribed stream neighborhood after changing other coordinates. -/
theorem BoardMap.projected (map : BoardMap M f) (sy : IU4102.val f s y)
    (head : BoardWord w s) (n : N M) :
    ∃ b : N M, ∀ q, ArrayOn M M.omega q → cylinder M n.v b y q →
      ∃ r z, IU4102.val f r z ∧ BoardWord w r ∧ ∀ i, M.mem i n.v → read M z i = read M q i := by
  obtain ⟨b,stay⟩ := map.openMap _ _ sy (lo w)
  refine ⟨b,?_⟩
  intro q aq near
  obtain ⟨z,az,close,pins⟩ := board_splice (IU4103.typed map.fn sy).2 aq near
  obtain ⟨r,rz,word⟩ := stay z az close
  exact ⟨r,z,rz,head.kept word,pins⟩

/-- The same bank works for every internal finite mark and every
assignment of distinct pool reals to that mark. -/
theorem BoardMap.sections (map : BoardMap M f) (tests : RealTests M.omega D) :
    ∃ G, Tests M M.omega M.empty G ∧ ∀ P, RawGoodSections M M.omega G P →
      ∀ a x, Small M a → M.sub a M.omega → ArrayOn M a x →
        (∀ i, M.mem i a → InPool M P (read M x i)) → Injects M a x →
      ∀ s y, IU4102.val f s y → (∀ i, M.mem i a → read M y i = read M x i) →
      ∀ d j : N M, ∃ t z, IU4102.val f t z ∧ SameWord s t d.v ∧
        (∀ i, M.mem i a → read M z i = read M x i) ∧ IU4102.row D j.v t := by
  obtain ⟨G,bank,get⟩ := map.tests tests
  refine ⟨G,bank,?_⟩
  intro P sections a x small aw ax pool inj s y sy old d j
  obtain ⟨gs,ay⟩ := IU4103.typed map.fn sy
  obtain ⟨w,len,head⟩ := board_word gs d
  obtain ⟨n,an⟩ := board_bound small aw
  obtain ⟨b,inside⟩ := map.projected sy head n
  obtain ⟨q,aq,pins,near,hit⟩ := extends_on_test sections small aw ax pool inj ay
    (small_nat n) (bounded_nat n) b (cp n (cp w j))
    (fun i _ ia _ _ => by rw [old i ia])
  rw [get,board_test_read aq] at hit
  rcases hit with ⟨m,miss⟩|⟨t,z,tz,word,ok,exact'⟩
  · obtain ⟨r,z,rz,word,match'⟩ := inside q aq near
    exact (miss ⟨r,z,rz,word,fun i hi _ _ => by rw [match' i hi]⟩).elim
  refine ⟨t,z,tz,?_,fun i ia => (exact' i (an i ia)).trans (pins i ia),ok⟩
  rw [← len]
  exact head.same gs (IU4103.typed map.fn tz).1 word

/-- This is a local one-test extension, so no additional determinacy
or global surjectivity assumption is needed. -/
theorem boardSections (tests : RealTests M.omega D)
    (gf : IU4102.graph f (fun s => IU4103.maps s M.omega M.omega) (ArrayOn M M.omega))
    (continuous : ∀ s x, IU4102.val f s x → ∀ n d : N M, ∃ m : N M,
      ∀ t y, IU4102.val f t y → SameWord s t m.v → cylinder M n.v d x y)
    (openMap : ∀ s x, IU4102.val f s x → ∀ d : N M, ∃ n : N M,
      ∀ y, ArrayOn M M.omega y → cylinder M M.omega n x y →
        ∃ t, IU4102.val f t y ∧ SameWord s t d.v) :
    ∃ G, Tests M M.omega M.empty G ∧ ∀ P, RawGoodSections M M.omega G P →
      ∀ a x, Small M a → M.sub a M.omega → ArrayOn M a x →
        (∀ i, M.mem i a → InPool M P (read M x i)) → Injects M a x →
      ∀ s y, IU4102.val f s y → (∀ i, M.mem i a → read M y i = read M x i) →
      ∀ d j : N M, ∃ t z, IU4102.val f t z ∧ SameWord s t d.v ∧
        (∀ i, M.mem i a → read M z i = read M x i) ∧ IU4102.row D j.v t :=
  BoardMap.sections ⟨gf,continuous,openMap⟩ tests

#print axioms BoardMap.projected
#print axioms BoardMap.sections
#print axioms boardSections
end IU4102.Native
