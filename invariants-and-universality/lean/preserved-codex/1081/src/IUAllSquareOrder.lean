import IUAllSquareRank

/-!
Order the square of an ordinal by maximum coordinate, then by first
and second coordinates. Its ground graph uses only comparisons of
ordinals by membership. Ordinal ranks witness well-foundedness externally.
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

open scoped Classical

def Top (x y m : Z) : Prop := (x ∈ y ∧ m = y) ∨ (x ∉ y ∧ m = x)

def topF (x y m : Tm) : Fm :=
  (x ∊ₘ y ∧ₘ m ≐ₘ y) ∨ₘ (negation (x ∊ₘ y) ∧ₘ m ≐ₘ x)

def Earlier (D p q : Z) : Prop :=
  ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D, ∃ d ∈ D, ∃ m ∈ D, ∃ n ∈ D,
    p = pair a b ∧ q = pair c d ∧ Top a b m ∧ Top c d n ∧
      (m ∈ n ∨ m = n ∧ (a ∈ c ∨ a = c ∧ b ∈ d))

def earlierF (D p q : Tm) : Fm :=
  Eb D fun a => Eb D fun b => Eb D fun c => Eb D fun d => Eb D fun m => Eb D fun n =>
    p ≐ₘ pack a b ∧ₘ q ≐ₘ pack c d ∧ₘ topF a b m ∧ₘ topF c d n ∧ₘ
      (m ∊ₘ n ∨ₘ m ≐ₘ n ∧ₘ (a ∊ₘ c ∨ₘ a ≐ₘ c ∧ₘ b ∊ₘ d))

def high (a b : Z) : Z := if a ∈ b then b else a

theorem top_iff (a b m : Z) : Top a b m ↔ m = high a b := by
  by_cases h : a ∈ b <;> simp [Top,high,h]

variable {M D a b c d : Z}

theorem high_mem (ha : a ∈ D) (hb : b ∈ D) : high a b ∈ D := by
  unfold high
  split <;> assumption

theorem high_spec (ha : a.IsOrdinal) (hb : b.IsOrdinal) :
    (a = high a b ∨ a ∈ high a b) ∧ (b = high a b ∨ b ∈ high a b) := by
  unfold high
  split
  · exact ⟨.inr ‹_›,.inl rfl⟩
  · exact ⟨.inl rfl,hb.eq_or_mem_of_subset ha ((ha.notMem_iff_subset hb).mp ‹_›)⟩

abbrev Key := Ordinal.{0} × Ordinal.{0} × Ordinal.{0}
abbrev Lex : Key → Key → Prop := Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))

def key (a b : Z) : Key := ((high a b).rank,a.rank,b.rank)

theorem earlier_iff (o : D.IsOrdinal) (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D) :
    Earlier D (pair a b) (pair c d) ↔ Lex (key a b) (key c d) := by
  have hm := high_mem ha hb
  have hn := high_mem hc hd
  simp only [Lex,key,Prod.lex_def,(o.mem hm).rank_lt_iff_mem (o.mem hn),
    (o.mem hm).rank_inj (o.mem hn),(o.mem ha).rank_lt_iff_mem (o.mem hc),
    (o.mem ha).rank_inj (o.mem hc),(o.mem hb).rank_lt_iff_mem (o.mem hd)]
  constructor
  · rintro ⟨i,_,j,_,k,_,l,_,m,_,n,_,p,q,u,v,e⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp p
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q
    rwa [← (top_iff _ _ _).mp u,← (top_iff _ _ _).mp v]
  · exact fun e => ⟨a,ha,b,hb,c,hc,d,hd,_,hm,_,hn,rfl,rfl,
      (top_iff _ _ _).mpr rfl,(top_iff _ _ _).mpr rfl,e⟩

/-- Every earlier pair lies in the square of the successor of the maximum. -/
theorem earlier_bound (o : D.IsOrdinal) (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D)
    (hd : d ∈ D) (e : Earlier D (pair a b) (pair c d)) :
    pair a b ∈ prod (insert (high c d) (high c d)) (insert (high c d) (high c d)) := by
  have l := (earlier_iff o ha hb hc hd).mp e
  have hm := o.mem (high_mem ha hb)
  have hn := o.mem (high_mem hc hd)
  have le : (high a b).rank ≤ (high c d).rank := by
    rcases Prod.lex_def.mp l with lt | ⟨eq,_⟩
    · exact le_of_lt lt
    · exact le_of_eq eq
  have sub : high a b ⊆ high c d := (hm.rank_le_iff_subset hn).mp le
  have step (x : Z) (hx : x = high a b ∨ x ∈ high a b) :
      x ∈ insert (high c d) (high c d) := by
    rcases hx with rfl | h
    · exact mem_insert_iff.mpr (hm.eq_or_mem_of_subset hn sub)
    · exact mem_insert_of_mem _ (sub h)
  obtain ⟨u,v⟩ := high_spec (o.mem ha) (o.mem hb)
  exact pair_mem_prod.mpr ⟨step a u,step b v⟩

theorem lexSquare (B : BoundedOps M) (hD : D ∈ M) (o : D.IsOrdinal)
    (small : ∀ m ∈ D, ¬ Emb M D (prod (insert m m) (insert m m))) :
    Emb M (prod D D) D := by
  have hA := B.prod hD hD
  obtain ⟨R,hR,r⟩ := relation B hA hA [D] (by simpa using hD)
    (earlierF (arg 3)) (by decide) (Earlier D) (fun _ _ _ => Iff.rfl)
  have rel {a b c d : Z} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D) :
      pair (pair a b) (pair c d) ∈ R ↔ Lex (key a b) (key c d) :=
    (r _ (pair_mem_prod.mpr ⟨ha,hb⟩) _ (pair_mem_prod.mpr ⟨hc,hd⟩)).trans
      (earlier_iff o ha hb hc hd)
  apply rankOrder B (R := R)
  refine ⟨hA,hD,hR,o,?_,?_,?_,?_⟩
  · intro x hx y hy z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp hx
    obtain ⟨c,hc,d,hd,rfl⟩ := mem_prod.mp hy
    obtain ⟨e,he,f,hf,rfl⟩ := mem_prod.mp hz
    rw [rel ha hb hc hd,rel hc hd he hf,rel ha hb he hf]
    exact Prod.Lex.trans
  · intro x hx y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp hx
    obtain ⟨c,hc,d,hd,rfl⟩ := mem_prod.mp hy
    rw [rel ha hb hc hd,rel hc hd ha hb]
    rcases trichotomous_of Lex (key a b) (key c d) with lt | eq | gt
    · exact .inl lt
    · obtain ⟨e,f⟩ := Prod.mk.inj (Prod.mk.inj eq).2
      exact .inr (.inl (pair_inj.mpr ⟨((o.mem ha).rank_inj (o.mem hc)).mp e,
        ((o.mem hb).rank_inj (o.mem hd)).mp f⟩))
    · exact .inr (.inr gt)
  · choose i hi j hj eq using fun p : ↥(prod D D) => mem_prod.mp p.property
    have wf : WellFounded Lex := wellFounded_lt.prod_lex (wellFounded_lt.prod_lex wellFounded_lt)
    apply Subrelation.wf _ (InvImage.wf (fun p => key (i p) (j p)) wf)
    intro x y h
    change pair x.val y.val ∈ R at h
    rw [eq x,eq y] at h
    exact (rel (hi x) (hj x) (hi y) (hj y)).mp h
  · intro x hx
    obtain ⟨c,hc,d,hd,rfl⟩ := mem_prod.mp hx
    have hm := high_mem hc hd
    have hh := B.transitive.mem_trans hm hD
    have hs : insert (high c d) (high c d) ∈ M := by
      rw [insert_eq]
      exact B.union (B.singleton hh) hh
    refine ⟨_,B.prod hs hs,?_,small _ hm⟩
    intro t ht e
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp ht
    exact earlier_bound o ha hb hc hd ((r _ ht _ hx).mp e)

end IU1081.Square
