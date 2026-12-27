import J223Tests
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Path
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}

/-- Agreement on all bands before each internal stage suffices
for membership when all such sections meet K. -/
def ClosedBands (M : Model.{u}) (K : M.obj) :=
  ∀ z, Rows M M.omega z → (∀ n : N M, ∃ t, M.mem t K ∧
    ∀ x : N M, lo x < n → row M t x.v = row M z x.v) → M.mem z K

namespace Plan
variable (P : Plan M)

def choose (K v t : M.obj) (n w : N M) :=
  pick (0 : N M) (Smallest (P.valid K v t n w))
def step (K v t : M.obj) (n w : N M) :=
  pushN w (P.choose K v t n w)
def word (K v t : M.obj) :=
  iter (cp 0 0) (P.step K v t)

theorem chooseD (K v t : M.obj) {n w : Γ → N M} (h : Num A n) (b : Num A w) :
    Num A (fun x => P.choose K v t (n x) (w x)) := by
  apply Num.pick (r:=fun x => Smallest (P.valid K v t (n x) (w x)))
  unfold Smallest
  repeat' first | with_reducible apply P.validD | cp223step

theorem stepD (K v t : M.obj) : Step (P.step K v t) := by
  intro Γ A n w h b
  unfold step pushN
  repeat' first | with_reducible apply P.chooseD | cp223step

theorem wordD (K v t : M.obj) {n : Γ → N M} (h : Num A n) :
    Num A (fun x => P.word K v t (n x)) := by
  apply Num.iter (s:=fun _ => P.step K v t) (Num.const _) h
  apply P.stepD <;> fo

theorem picked (u : P.regular K) (g : P.passes K v t) (h : lo w = n)
    (b : P.live K n (P.table v t w)) : P.valid K v t n w (P.choose K v t n w) := by
  obtain ⟨k,l⟩ := least (P:=P.valid K v t n w)
    (by apply P.validD <;> fo) (P.extension u g h b)
  rw [choose,pick_spec l (fun _ m => m.eq l)]
  exact l.1

theorem word_next (K v t : M.obj) (n : N M) :
    P.word K v t (S n) = pushN (P.word K v t n) (P.choose K v t n (P.word K v t n)) :=
  iter_succ _ (P.stepD K v t) n

theorem always (u : P.regular K) (g : P.passes K v t) (a : P.live K 0 v) (n : N M) :
    lo (P.word K v t n) = n ∧ P.live K n (P.table v t (P.word K v t n)) := by
  let B := fun i => lo (P.word K v t i) = i ∧ P.live K i (P.table v t (P.word K v t i))
  have d : D (base M) (fun x => B (asN M x)) := by
    unfold B
    repeat' first | with_reducible apply P.liveD | with_reducible apply P.tableD
                  | with_reducible apply P.wordD | cp223step
  apply D.ind (r:=B) d _ _ n
  · unfold B word
    rw [iter_zero _ (P.stepD K v t),lo_cp]
    exact (and_iff_right rfl).mpr ((P.live_eq (P.table_start v t _)).mpr a)
  intro i b
  unfold B
  rw [P.word_next]
  exact ⟨by rw [pushN,lo_cp,b.1],(P.picked u g b.1 b.2).1⟩

def path (K v t : M.obj) := array M M.omega (fun x =>
  P.cell v t x (look (P.word K v t (S (lo (asN M x)))) (lo (asN M x))))

theorem path_at (K v t : M.obj) (hi : M.mem i M.omega) :
    read M (P.path K v t) i = P.cell v t i
      (look (P.word K v t (S (lo (asN M i)))) (lo (asN M i))) := by
  apply array_read (array_spec (f:=fun x => P.cell v t x
    (look (P.word K v t (S (lo (asN M x)))) (lo (asN M x)))) ?_) hi
  apply P.cellD (V.const _) (V.const _) (V.root _)
  apply Num.look (P.wordD _ _ _ (by fu)) (by fu)

theorem follows (u : P.regular K) (g : P.passes K v t) (a : P.live K 0 v) (n : N M) :
    Same M (P.mask n) (P.path K v t) (P.table v t (P.word K v t n)) := by
  let B := fun i => Same M (P.mask i) (P.path K v t) (P.table v t (P.word K v t i))
  have d : D (base M) (fun x => B (asN M x)) := by
    unfold B Same row
    repeat' first | with_reducible apply eqReal | with_reducible apply P.maskD
                  | with_reducible apply P.tableD | with_reducible apply P.wordD | cp223step
  apply D.ind (r:=B) d _ _ n
  · intro i hi
    obtain ⟨q,k⟩ := (P.mask_spec _ _).mp hi
    unfold row
    rw [P.path_at _ _ _ q,P.table_at _ _ _ q]
    simp only [cell,ite_eq_right (fun h => lt0 _ (k h))]
  intro m h i hi
  by_cases e : M.mem i (P.mask m)
  · apply (h i e).trans
    rw [P.word_next]
    exact ((P.table_past v t (P.word K v t m) _) _ (by rwa [(P.always u g a m).1])).symm
  obtain ⟨j,_,b,i',_,rfl⟩ := P.newly hi e
  unfold row
  rw [P.path_at _ _ _ (P.mask_sub _ _ hi),P.table_at _ _ _ (P.mask_sub _ _ hi),
     P.address,b]

theorem readback (u : P.regular K) (g : P.passes K v t) (a : P.live K 0 v)
    (c : ClosedBands M K) :
    ∃ z, M.mem z K ∧ ∀ j, M.mem j P.J → P.out j z = degree (P.signal t (P.tag j)) := by
  let z := restrict M M.omega (P.path K v t)
  have s (n : N M) : Same M (P.mask n) z (P.table v t (P.word K v t n)) := by
    intro i hi
    unfold z
    rw [restrict_at (P.mask_sub _ _ hi)]
    exact P.follows u g a n _ hi
  have hz : M.mem z K := by
    apply c _ (restricted _ _ _)
    intro n
    obtain ⟨r,h,f⟩ := P.live_witness (P.always u g a n).2
    refine ⟨r,h,fun x hx => f.chain (s n).rev _ ?_⟩
    exact (P.mask_spec _ _).mpr ⟨x.ok,fun _ => by rwa [asN_v]⟩
  refine ⟨z,hz,?_⟩
  intro j hj
  obtain ⟨l,b⟩ := P.always u g a (P.tag j)
  obtain ⟨r,hr,f,d⟩ := (P.picked u g l b).2 j hj rfl
  refine (P.out_eq (u _ hz _ hj) (u _ hr _ hj) ?_).trans d
  have m := s (S (P.tag j))
  rw [P.word_next] at m
  exact fun i _ => m.chain f.rev _ (P.prior (next _) i)

end Plan
end IU223FO.Path
