import IU4101AlignedCore
import IU4101ClosedShapeCode
import IU4102ObserverOpenMaps

open IU16410 IU823FO IU4101ADRecoding IU311Internal Classical
noncomputable section
namespace IU4102.Native
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instBoardMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
variable {f D G a s t x y z P : M.obj} {m n d j w : N M}

open IU4101ClosedShapeCode

structure BoardMap (M : Model.{u}) (f : M.obj) : Prop where
  fn : IU4102.graph f (fun s => IU4103.maps s M.omega M.omega) (ArrayOn M M.omega)
  continuous : ∀ s x, IU4102.val f s x → ∀ n d : N M, ∃ m : N M,
    ∀ t y, IU4102.val f t y → SameWord s t m.v → cylinder M n.v d x y
  openMap : ∀ s x, IU4102.val f s x → ∀ d : N M, ∃ n : N M,
    ∀ y, ArrayOn M M.omega y → cylinder M M.omega n x y →
      ∃ t, IU4102.val f t y ∧ SameWord s t d.v

def BoardWord (w : N M) (s : M.obj) : Prop :=
  ∀ i : N M, i < lo w → IU4102.val s i.v (look w i).v

theorem board_word_code {w : Γ → N M} {s : Γ → M.obj} (dw : Num A w) (ds : V A s) :
    IU823FO.D A (fun t => BoardWord (w t) (s t)) := by
  apply IU823FO.D.allN
  let i := Num.norm (V.last A)
  exact (i.lt dw.lo.up).imp (val_code' ds.up i.v (dw.up.look i).v)

theorem board_word (gs : IU4103.maps s M.omega M.omega) (d : N M) :
    ∃ w : N M, lo w = d ∧ BoardWord w s := by
  have inside : Inside (IU823FO.val M s) := ⟨s,(numeric_play_iff s).mp gs⟩
  refine ⟨IU823FO.tab d (IU823FO.val M s),lo_tab _ _,?_⟩
  intro i lt
  rw [lo_tab] at lt
  rw [look_tab inside lt]
  exact (val_iff _ _ _).mpr (((numeric_play_iff s).mp gs _).mpr ⟨i,rfl⟩)

theorem BoardWord.kept (h : BoardWord w s) (eq : SameWord s t (lo w).v) : BoardWord w t :=
  fun i hi => (eq i.v _ hi).mp (h i hi)

theorem BoardWord.same (gs : IU4103.maps s M.omega M.omega) (gt : IU4103.maps t M.omega M.omega)
    (hs : BoardWord w s) (ht : BoardWord w t) : SameWord s t (lo w).v := by
  intro i v hi
  let k : N M := ⟨i,bounded_nat (lo w) _ hi⟩
  exact ⟨fun h => IU4103.unique gs (hs k hi) h ▸ ht k hi,
    fun h => IU4103.unique gt (ht k hi) h ▸ hs k hi⟩

theorem board_cut (eq : SameWord s t m.v) (le : n ≤ m) : SameWord s t n.v :=
  eq.cut (fun i hi => tll (a:=⟨i,bounded_nat n _ hi⟩) hi le)

/-- Replace only the first n columns. This turns a product cylinder on a
finite set of slots into a uniform cylinder with the same bit width. -/
theorem board_splice (hx : ArrayOn M M.omega x) (hy : ArrayOn M M.omega y)
    (near : cylinder M n.v d x y) :
    ∃ z, ArrayOn M M.omega z ∧ cylinder M M.omega d x z ∧
      ∀ i, M.mem i n.v → read M z i = read M y i := by
  let z := glue M M.omega n.v y x
  have rd (i : M.obj) (hi : M.mem i M.omega) : read M z i =
      if M.mem i n.v then read M y i else read M x i := (glue_spec _ _ _ _).2 _ hi
  refine ⟨z,⟨(glue_spec _ _ _ _).1,?_⟩,?_,fun i hi =>
    (rd i (bounded_nat n _ hi)).trans (ite_eq_left hi)⟩
  · intro i iw
    rw [rd i iw]
    split
    · exact hy.2 _ iw
    exact hx.2 _ iw
  intro i iw k kd
  rw [rd i iw]
  split
  · exact near i (by assumption) k kd
  exact Iff.rfl

theorem board_bound (ha : Small M a) (aw : M.sub a M.omega) :
    ∃ n : N M, M.sub a n.v := by
  obtain ⟨n,bd⟩ := ha.bound N.v (Num.norm (V.root M)).v (fun _ _ eq => N.ext eq)
  refine ⟨n,?_⟩
  intro i hi
  let k : N M := ⟨i,aw _ hi⟩
  exact (split_lt k n).resolve_right (fun le => bd k le hi)

#print axioms board_word
#print axioms BoardWord.same
#print axioms board_splice
#print axioms board_bound
end IU4102.Native
