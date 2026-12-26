import IUAllSquareOrder
import IUOrdinal

/-!
# Ground injections for the square of an infinite set

We use choice once, to enumerate the set by an ordinal. In the ordinal
induction step, an injection into a smaller ordinal reduces the problem
by composition. Otherwise the ordinal is a limit and every predecessor
square is too small to contain a copy of it. Ranking pairs by the order
of maximum coordinate therefore gives the desired ground injection.

Infinitude in the hypothesis is external. All maps used for the conclusion
and in the induction step are constructed in the model.
-/

set_option autoImplicit false
noncomputable section

namespace IU1081.Square
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet IU1082 IU1082.Conventional

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:30 " ∨ₘ " => either
local infixr:25 " ⟹ₘ " => implies


variable {M X Y D : Z}

theorem finiteInsert (h : Finite (↥X)) : Finite (↥(insert X X)) := by
  have fin : (X : Set Z).Finite := Set.finite_coe_iff.mp h
  change Finite (↥((insert X X : Z) : Set Z))
  rw [coe_insert]
  exact Set.finite_coe_iff.mpr (fin.insert X)

theorem finiteProd (h : Finite (↥X)) : Finite (↥(prod X X)) := by
  let f : ↥X × ↥X → ↥(prod X X) := fun p =>
    ⟨pair p.1.val p.2.val,pair_mem_prod.mpr ⟨p.1.property,p.2.property⟩⟩
  apply Finite.of_surjective f
  intro e
  obtain ⟨x,hx,y,hy,eq⟩ := mem_prod.mp e.property
  exact ⟨(⟨x,hx⟩,⟨y,hy⟩),Subtype.ext eq.symm⟩

theorem omegaSub (o : D.IsOrdinal) (hi : Infinite (↥D)) : ZFSet.omega ⊆ D := by
  have fin (n : ℕ) : Finite (↥(nat n)) := by
    induction n with
    | zero =>
      rw [nat,Nat.cast_zero,Ordinal.toZFSet_zero]
      change Finite (↥((∅ : Z) : Set Z))
      rw [coe_empty]
      infer_instance
    | succ n ih =>
      rw [nat,Nat.cast_succ,Ordinal.toZFSet_add_one]
      exact finiteInsert ih
  intro x hx
  rw [omega_eq_nat_range] at hx
  obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hx
  by_contra h
  have sub := ((isOrdinal_toZFSet (n : Ordinal.{0})).notMem_iff_subset o).mp h
  have small := fin n
  exact hi.not_finite (Finite.of_injective (fun a : ↥D => (⟨a.val,sub a.property⟩ : ↥(nat n)))
    (fun _ _ e => Subtype.ext (congrArg (fun x : ↥(nat n) => x.val) e)))

variable (B : BoundedOps M)
include B

theorem inclusion (hx : X ∈ M) (hy : Y ∈ M) (sub : X ⊆ Y) : Emb M X Y := by
  obtain ⟨G,hG,g⟩ := relation B hx hy [] (by simp)
    equal (by decide) (fun x y => x = y) (fun _ _ _ => Iff.rfl)
  refine ⟨G,hG,?_,?_,?_⟩
  · exact fun x h => ⟨x,sub h,(g _ h _ (sub h)).mpr rfl⟩
  · exact fun _ h _ k _ l e f => ((g _ h _ k).mp e).symm.trans ((g _ h _ l).mp f)
  · exact fun _ h _ k _ l e f => ((g _ k _ h).mp e).trans ((g _ l _ h).mp f).symm

/-- Use one column for the old points and another for the new point. -/
theorem tag (hx : X ∈ M) (hi : Infinite (↥X)) :
    Emb M (insert X X) (prod X X) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,ne⟩ := exists_pair_ne (↥X)
  have ab : a ≠ b := fun e => ne (Subtype.ext e)
  have hs : insert X X ∈ M := by
    rw [insert_eq]
    exact B.union (B.singleton hx) hx
  obtain ⟨G,hG,g⟩ := relation B hs (B.prod hx hx) [X,a,b]
    (by simp [hx,B.transitive.mem_trans ha hx,B.transitive.mem_trans hb hx])
    (fun x y => (x ∊ₘ arg 3 ∧ₘ y ≐ₘ pack x (arg 4)) ∨ₘ
      (x ≐ₘ arg 3 ∧ₘ y ≐ₘ pack (arg 4) (arg 5))) (by decide)
    (fun x y => (x ∈ X ∧ y = pair x a) ∨ (x = X ∧ y = pair a b)) (fun _ _ _ => Iff.rfl)
  refine ⟨G,hG,?_,?_,?_⟩
  · intro x h
    rcases mem_insert_iff.mp h with rfl | k
    · have ht := pair_mem_prod.mpr ⟨ha,hb⟩
      exact ⟨_,ht,(g _ h _ ht).mpr (.inr ⟨rfl,rfl⟩)⟩
    · have ht := pair_mem_prod.mpr ⟨k,ha⟩
      exact ⟨_,ht,(g _ h _ ht).mpr (.inl ⟨k,rfl⟩)⟩
  · intro x h y k z l e f
    rcases (g _ h _ k).mp e with ⟨u,rfl⟩ | ⟨rfl,rfl⟩
    · rcases (g _ h _ l).mp f with ⟨_,rfl⟩ | ⟨rfl,_⟩
      · rfl
      · exact (mem_irrefl _ u).elim
    · rcases (g _ h _ l).mp f with ⟨v,_⟩ | ⟨_,rfl⟩
      · exact (mem_irrefl _ v).elim
      · rfl
  · intro y h x k z l e f
    rcases (g _ k _ h).mp e with ⟨_,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases (g _ l _ h).mp f with ⟨_,p⟩ | ⟨rfl,p⟩
    · exact (pair_inj.mp p).1
    · exact (ab (pair_inj.mp p).2).elim
    · exact (ab (pair_inj.mp p).2.symm).elim
    · rfl

theorem ordinalSquare (hD : D ∈ M) (o : D.IsOrdinal) (hi : Infinite (↥D)) :
    Emb M (prod D D) D := by
  induction D using mem_wf.induction with
  | h D ih =>
    by_cases smaller : ∃ t ∈ D, Emb M D t
    · obtain ⟨t,ht,e⟩ := smaller
      have hm := B.transitive.mem_trans ht hD
      have sq := ih t ht hm (o.mem ht) (e.infinite hi)
      exact comp B (B.prod hD hD) hm hD
        (comp B (B.prod hD hD) (B.prod hm hm) hm (lift B hD hm hD hm e e) sq)
        (inclusion B hm hD (o.subset_of_mem ht))
    have lim (m : Z) (hm : m ∈ D) : insert m m ∈ D := by
      have sub : insert m m ⊆ D := by
        intro x hx
        rcases mem_insert_iff.mp hx with rfl | e
        · exact hm
        · exact o.mem_trans e hm
      rcases (isOrdinal_succ (o.mem hm)).eq_or_mem_of_subset o sub with eq | h
      · exfalso
        apply smaller
        refine ⟨m,hm,?_⟩
        have h := B.transitive.mem_trans hm hD
        have im : Infinite (↥m) := not_finite_iff_infinite.mp fun f =>
          hi.not_finite (eq ▸ finiteInsert f)
        have sq := ih m hm h (o.mem hm) im
        have edge : Emb M D (prod m m) := eq ▸ tag B h im
        exact comp B hD (B.prod h h) h edge sq
      · exact h
    apply lexSquare B hD o
    intro m hm e
    have hs := lim m hm
    have h := B.transitive.mem_trans hs hD
    have i := e.infinite hi
    have inf : Infinite (↥(insert m m)) :=
      not_finite_iff_infinite.mp fun f => i.not_finite (finiteProd f)
    exact smaller ⟨_,hs,comp B hD (B.prod h h) h e (ih _ hs h (o.mem hs) inf)⟩

end IU1081.Square

namespace IU1081
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet IU1082 IU1082.Conventional

def squareSentences : List Formula := [wellOrderAxiom]

theorem squareClosed (s : Formula) (hs : s ∈ squareSentences) : s.Scoped 0 := by
  obtain rfl := List.mem_singleton.mp hs
  exact wellOrderClosed

theorem square_of_sentences {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
    (B : BoundedOps M) (h : ∀ s ∈ squareSentences, s.Realize M [])
    {X : ZFSet.{0}} (hx : X ∈ M) (hi : Infinite (↥X)) :
    (∃ F ∈ M, Inj (prod X X) X F) ∧ (∃ F ∈ M, Inj (prod ZFSet.omega X) X F) := by
  obtain ⟨D,hD,o,F,hF,f,onto,_⟩ :=
    wellOrder_of_realize P hM (h _ (List.mem_singleton.mpr rfl)) hx
  have u : Square.Emb M X D := ⟨F,hF,f⟩
  have v := Square.reverse B hx hD hF f onto
  have i := u.infinite hi
  have t := Square.comp B (B.prod hD hD) hD hx (Square.ordinalSquare B hD o i) v
  have w := Square.inclusion B B.infinity hD (Square.omegaSub o i)
  exact ⟨Square.comp B (B.prod hx hx) (B.prod hD hD) hx (Square.lift B hx hD hx hD u u) t,
    Square.comp B (B.prod B.infinity hx) (B.prod hD hD) hx
      (Square.lift B B.infinity hD hx hD w u) t⟩

end IU1081
