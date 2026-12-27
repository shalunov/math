import IU885InternalBlocks
import Mathlib.Tactic.Ring

/-! Cardinal arithmetic on internally finite sets of the fixed membership model. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

variable {X Y Z x y i f : M}
attribute [local instance] IU845.Join.same

def SizeAt (X i : M) := i ∈ₘ ωₘ ∧ IU845.Equinum X i

theorem sized (k : KFin X) : ∃ a : Amount M, IU844.Size X (count a) := by
  obtain ⟨n,f,h,b⟩ := Column.finite_iff.mp k
  exact ⟨⟨n,nat822.mpr h⟩,(size_iff h).mp
    (IU845.Equinum.sym ⟨f,graph845 b.1,b.2⟩ (IU851.Join.host (model M)))⟩

noncomputable def card (X : M) : Amount M := by
  classical
  exact if k : KFin X then (sized k).choose else 0

theorem spec (k : KFin X) : IU844.Size X (count (card X)) := by
  rw [card,dite_eq_left k]
  exact (sized k).choose_spec

theorem sizeAt (k : KFin X) : SizeAt X i ↔ i = (card X).val := by
  constructor
  · rintro ⟨h,e⟩
    exact congrArg IU844.Num.val (((size_iff h).mp e).unique (spec k))
  · rintro rfl
    exact ⟨nat822.mp (card X).ok,(size_iff (nat822.mp (card X).ok)).mpr (spec k)⟩

theorem card_eq (k : KFin X) {a : Amount M} (s : IU844.Size X (count a)) : card X = a :=
  Num.ext (congrArg IU844.Num.val ((spec k).unique s))

theorem count_add (a b : Amount M) : count (a+b) = count a + count b := by
  symm
  apply IU844.Num.add_eq
  exact (IU845.Join.add (w:=(ωₘ : M)) (n:=(a+b).val) (nat822.mp (a+b).ok)).mp
    ((add_agree (nat822.mp a.ok) (nat822.mp b.ok)).mpr (a.adds b))

theorem empty_card : card (∅ₘ : M) = 0 := by
  apply card_eq k_empty
  have z : count (0 : Amount M) = 0 := IU844.Num.ext
    (IU822Internal.zf_zero_unique (zf822 M) (Num.is_zero (zf822 M)) zero)
  rw [z]
  exact IU844.Size.empty zero

theorem singleton (x : M) : KFin (pair x x) ∧ card (pair x x) = 1 := by
  have q : ∀ y, y ∈ₘ pair x x ↔ y = x := fun _ => by rw [pair_spec,or_self]
  have k := k_empty.add (x:=x) (b:=pair x x) (fun y => by rw [q,or_iff_right (zero y)])
  refine ⟨k,card_eq k ?_⟩
  have z : count (1 : Amount M) = 1 := IU844.Num.ext (count_one M)
  rw [z]
  exact IU844.Size.singleton x q

theorem sum_card (k : KFin X) (l : KFin Y) (d : ∀ i, i ∈ₘ X → ¬ i ∈ₘ Y)
    (p : Cup X Y Z) : card Z = card X + card Y := by
  apply card_eq (k.cup l p)
  rw [count_add]
  exact (spec k).union (spec l) d p

theorem card_add (k : KFin X) (a : Adds X x Y) (h : ¬ x ∈ₘ X) :
    card Y = card X + 1 := by
  rw [←(singleton x).2]
  refine sum_card k (singleton x).1 ?_ (fun i => by rw [a,pair_spec,or_self])
  exact fun i hi e => h ((pair_spec.mp e).elim id id ▸ hi)

theorem times_card (k : KFin X) (l : KFin Y) :
    card (prod X Y) = card X * card Y := by
  apply card_eq (k.product l)
  rw [count_mul]
  exact (spec k).product (spec l) (prod_spec _ _)

theorem card_nat (a : Amount M) : card a.val = a :=
  card_eq (k_nat _ (nat822.mp a.ok)) (IU844.Size.self (count a))

theorem card_le (k : KFin Y) (s : Sub X Y) : card X ≤ card Y := by
  have e := (spec (Column.k_subset k s)).le (spec k) (IU844.Sub.embeds s (arithmetic M).zf)
  exact le_of_not_gt (fun u => mem_irrefl _ (e _ u))

theorem card_pos (k : KFin X) (h : x ∈ₘ X) : 0 < card X := by
  apply lt_of_lt_of_le (show (0 : Amount M) < 1 from zero_lt_one)
  rw [←(singleton x).2]
  exact card_le k (fun i e => ((pair_spec.mp e).elim id id : i = x).symm ▸ h)

theorem bij_card (k : KFin X) (l : KFin Y) (b : Bijection f X Y) : card X = card Y := by
  symm
  exact card_eq l ((spec k).move (IU845.Join.equip.mp ⟨f,graph845 b.1,b.2⟩))

