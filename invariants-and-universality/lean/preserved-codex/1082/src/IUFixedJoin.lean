import IUFixedCalculus
import IUFixedCut

/-!
# Internal derivations for the cut of a countable union

Each split reads two entries of smaller height. In the converse direction
the union of two internal derivations preserves all their entries. A new
root above both heights witnesses the strict averaging rule.
-/

set_option autoImplicit false
noncomputable section

namespace IU1082.Conventional.Calculus.Setup

open IUActualGroundForcing ZFSet Mass MeasureTheory
open InvariantsUniversality.JPCube (Cantor)

variable {M : Z} {a : Data Z} (S : Setup M a) {F g : Z}

private theorem prob_mono {V W : Set Cantor} (sub : V ⊆ W)
    {n : ℕ} (s : Fin n → Bool) : probability V s ≤ probability W s :=
  div_le_div_of_nonneg_right (measureReal_mono (Set.inter_subset_inter_right _ sub))
    measureReal_nonneg

private theorem cut_le {V : Set Cantor} {n : ℕ} {s : Fin n → Bool} {q : Frac}
    (h : Below (probability V s) q) : q.val ≤ probability V s := by
  rcases h with rfl | h
  · rw [zero_val]
    exact Mass.nonneg V s
  · exact h.le

private theorem rule_mono {d D h k q : Z} (sub : d ⊆ D)
    (step : a.Leaf F g k q ∨ a.Split d h k q) :
    a.Leaf F g k q ∨ a.Split D h k q := by
  rcases step with leaf | ⟨l,hl,r,hr,u,hu,v,hv,b,hb,c,hc,L,R,T,e₁,e₂⟩
  · exact .inl leaf
  · exact .inr ⟨l,hl,r,hr,u,hu,v,hv,b,hb,c,hc,L,R,T,sub e₁,sub e₂⟩

include S

private theorem proof_bound {d : Z} (hd : d ∈ a.J) : d ⊆ prod a.w (prod a.w a.Q) :=
  (S.proofs _ (S.ops.transitive.mem_trans hd S.memJ)).mp hd

private theorem singleton_proof (h k : ℕ) (q : Frac) :
    ({pair (nat h) (pair (nat k) q.code)} : Z) ∈ a.J := by
  have t := pair_mem_prod.mpr ⟨S.wn h,pair_mem_prod.mpr ⟨S.wn k,S.frac q⟩⟩
  have bound := S.ops.prod S.memw (S.ops.prod S.memw S.memQ)
  have he := S.ops.transitive.mem_trans t bound
  apply (S.proofs _ (S.ops.toGroundBase.singleton he)).mpr
  intro e hx
  rw [mem_singleton.mp hx]
  exact t

private theorem union_proof {d D : Z} (hd : d ∈ a.J) (hD : D ∈ a.J) : d ∪ D ∈ a.J := by
  have hm := S.ops.toGroundBase.union (S.ops.transitive.mem_trans hd S.memJ)
    (S.ops.transitive.mem_trans hD S.memJ)
  exact (S.proofs _ hm).mpr fun _ he =>
    (mem_union.mp he).elim (fun e => S.proof_bound hd e) (fun e => S.proof_bound hD e)

private theorem from_leaf {k : ℕ} {q : Frac} (h : a.Leaf F g (nat k) q.code) :
    a.Join F g (nat k) q.code := by
  refine ⟨_,S.singleton_proof 0 k q,?_,_,S.wn 0,mem_singleton.mpr rfl⟩
  intro b _ l _ v _ he
  obtain ⟨rfl,eq⟩ := pair_inj.mp (mem_singleton.mp he)
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  exact .inl h

private theorem from_split {n : ℕ} (s : Fin n → Bool) (q r u : Frac)
    (left : a.Join F g (nat (Dyadic.number (Fin.snoc s false))) r.code)
    (right : a.Join F g (nat (Dyadic.number (Fin.snoc s true))) u.code)
    (lt : 2 * q.val < r.val + u.val) :
    a.Join F g (nat (Dyadic.number s)) q.code := by
  obtain ⟨d,hd,ld,b,hb,eb⟩ := left
  obtain ⟨D,hD,rd,c,hc,ec⟩ := right
  obtain ⟨i,rfl⟩ := S.index hb
  obtain ⟨j,rfl⟩ := S.index hc
  let h := max i j + 1
  let root := pair (nat h) (pair (nat (Dyadic.number s)) q.code)
  let H := ({root} : Z) ∪ (d ∪ D)
  have dl : d ⊆ H := fun _ he => mem_union.mpr (.inr (mem_union.mpr (.inl he)))
  have dr : D ⊆ H := fun _ he => mem_union.mpr (.inr (mem_union.mpr (.inr he)))
  have hH : H ∈ a.J :=
    S.union_proof (S.singleton_proof h _ q) (S.union_proof hd hD)
  refine ⟨H,hH,?_,_,S.wn h,mem_union.mpr (.inl (mem_singleton.mpr rfl))⟩
  intro a' ha k hk p hp he
  rcases mem_union.mp he with hr | old
  · obtain ⟨rfl,eq⟩ := pair_inj.mp (mem_singleton.mp hr)
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    have hi : nat i ∈ nat h := by
      rw [nat,nat,Ordinal.toZFSet_mem_toZFSet_iff,Nat.cast_lt]
      exact Nat.lt_succ_of_le (le_max_left i j)
    have hj : nat j ∈ nat h := by
      rw [nat,nat,Ordinal.toZFSet_mem_toZFSet_iff,Nat.cast_lt]
      exact Nat.lt_succ_of_le (le_max_right i j)
    exact .inr ⟨_,S.wn (Dyadic.number (Fin.snoc s false)),_,S.wn (Dyadic.number (Fin.snoc s true)),
      _,S.frac r,_,S.frac u,_,hi,_,hj,(S.children n s _).1.mpr rfl,
      (S.children n s _).2.mpr rfl,(S.T q r u).mpr lt,dl eb,dr ec⟩
  · rcases mem_union.mp old with e | e
    · exact rule_mono dl (ld a' ha k hk p hp e)
    · exact rule_mono dr (rd a' ha k hk p hp e)

private theorem derivation_sound (U : ℕ → Set Cantor) (hm : ∀ i, MeasurableSet (U i))
    (leaf : ∀ {n : ℕ} (s : Fin n → Bool) (q : Frac),
      a.Leaf F g (nat (Dyadic.number s)) q.code ↔ ∃ i, Below (probability (U i) s) q)
    {d : Z} (hd : d ∈ a.J) (H : a.Derivation F g d)
    (h : Z) {n : ℕ} (s : Fin n → Bool) (q : Frac)
    (he : pair h (pair (nat (Dyadic.number s)) q.code) ∈ d) :
    Below (probability (⋃ i, U i) s) q := by
  induction h using ZFSet.inductionOn generalizing n q with
  | h h ih =>
    have hh := (pair_mem_prod.mp (S.proof_bound hd he)).1
    rcases H h hh _ (S.wn _) _ (S.frac q) he with t |
      ⟨l,hl,r,hr,u,hu,v,hv,b,hb,c,hc,L,R,T,eb,ec⟩
    · obtain ⟨i,hi⟩ := (leaf s q).mp t
      rcases hi with hz | hq
      · exact .inl hz
      · exact .inr (hq.trans_le (prob_mono (Set.subset_iUnion U i) s))
    · obtain ⟨i,rfl⟩ := S.index hl
      obtain ⟨j,rfl⟩ := S.index hr
      obtain ⟨x,rfl⟩ := (S.Q _).mp hu
      obtain ⟨y,rfl⟩ := (S.Q _).mp hv
      obtain rfl := (S.children n s i).1.mp L
      obtain rfl := (S.children n s j).2.mp R
      have hx := cut_le (ih b hb (Fin.snoc s false) x eb)
      have hy := cut_le (ih c hc (Fin.snoc s true) y ec)
      have hq := (S.T q x y).mp T
      apply Or.inr
      rw [Mass.split (MeasurableSet.iUnion hm)]
      linarith only [hx,hy,hq]

theorem join_iff (U : ℕ → Set Cantor) (hm : ∀ i, MeasurableSet (U i))
    (leaf : ∀ {n : ℕ} (s : Fin n → Bool) (q : Frac),
      a.Leaf F g (nat (Dyadic.number s)) q.code ↔ ∃ i, Below (probability (U i) s) q)
    {n : ℕ} (s : Fin n → Bool) (q : Frac) :
    a.Join F g (nat (Dyadic.number s)) q.code ↔ Below (probability (⋃ i, U i) s) q := by
  refine Mass.completion U hm (fun {_} t r => a.Join F g (nat (Dyadic.number t)) r.code)
    ?_ ?_ (fun {_} t r x y => S.from_split t r x y) s q
  · rintro m t r ⟨d,hd,H,h,_,he⟩
    exact S.derivation_sound U hm leaf hd H h t r he
  · exact fun i {_} t r hi => S.from_leaf ((leaf t r).mpr ⟨i,hi⟩)

end IU1082.Conventional.Calculus.Setup
