import IU11121Names

/-! A countable family of dense tests sufficient for the satisfaction
induction, including failures of universal quantifiers with a witness.
Tests for all internal dense sets are included, whether definable or not. -/
open IU16410 Set
namespace IU11121.Forcing
variable {M : Sets.{0}} (P : Order M)

def Misses (R : M.obj → Prop) (p : M.obj) : Prop := ∀ q, Refines P q p → ¬ R q

def DecidesAt (R : M.obj → Prop) (p : M.obj) : Prop := R p ∨ Misses P R p

def Bad (s : ℕ → M.obj) (a : Formula) (p : M.obj) : Prop :=
  ∃ x, Misses P (Forces P (push x s) a) p

structure Generic (G : Set M.obj) : Prop where
  nonempty : G.Nonempty
  valid : ∀ p ∈ G, P.valid p
  weaker : ∀ p ∈ G, ∀ q, Refines P p q → q ∈ G
  directed : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, Refines P r p ∧ Refines P r q
  ground : ∀ d, ∃ p ∈ G, DecidesAt P (fun x => M.mem x d) p
  decide : ∀ s a, ∃ p ∈ G, DecidesAt P (Forces P s a) p
  failure : ∀ s a, ∃ p ∈ G, DecidesAt P (Bad P s a) p

abbrev Param (S : Sets.{0}) := Σ a : Formula, Fin (Hull.width a) → S.obj
abbrev Query (S : Sets.{0}) := S.obj ⊕ (Bool × Param S)

def pad (k : Param M) (i : ℕ) : M.obj :=
  if h : i < Hull.width k.1 then k.2 ⟨i,h⟩ else M.empty

def test : Query M → M.obj → Prop
  | .inl d => fun x => M.mem x d
  | .inr (true,k) => Forces P (pad k) k.1
  | .inr (false,k) => Bad P (pad k) k.1

theorem generate [Countable M.obj] {p : M.obj} (hp : P.valid p) :
    ∃ G, Generic P G ∧ p ∈ G := by
  classical
  have : Nonempty (Query M) := ⟨.inl p⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (Query M)
  let V := {v // P.valid v}
  have step (n : ℕ) (v : V) : ∃ w : V,
      Refines P w.val v.val ∧ DecidesAt P (test P (e n)) w.val := by
    by_cases h : ∃ q, Refines P q v.val ∧ test P (e n) q
    · obtain ⟨q,l,t⟩ := h
      exact ⟨⟨q,l.1⟩,l,Or.inl t⟩
    · exact ⟨v,self v.property,Or.inr fun q g t => h ⟨q,g,t⟩⟩
  let seq : ℕ → V := Nat.rec ⟨p,hp⟩ (fun n v => (step n v).choose)
  have chain (m n : ℕ) (h : m ≤ n) : Refines P (seq n).val (seq m).val := by
    induction n,h using Nat.le_induction with
    | base => exact self (seq _).property
    | succ n _ ih => exact (step n (seq n)).choose_spec.1.trans ih
  let G := {q | ∃ n, Refines P (seq n).val q}
  have hit (n : ℕ) : (seq n).val ∈ G := ⟨n,self (seq n).property⟩
  have meet (i : Query M) : ∃ q ∈ G, DecidesAt P (test P i) q := by
    obtain ⟨n,rfl⟩ := he i
    exact ⟨_,hit (n+1),(step n (seq n)).choose_spec.2⟩
  have param (s : ℕ → M.obj) (a : Formula) :
      ∃ k : Param M, Forces P s a = test P (.inr (true,k)) ∧
        Bad P s a = test P (.inr (false,k)) := by
    let k : Param M := ⟨a,fun i => s i.val⟩
    have h : Hull.Agree (Hull.width a) s (pad k) := by
      intro i hi
      simp only [pad,k,dite_eq_left hi]
    refine ⟨k,finite P a _ _ h,?_⟩
    change Bad P s a = Bad P (pad k) a
    funext p
    apply propext
    apply exists_congr
    intro x
    rw [finite P a _ _ (Hull.extend h x)]
  refine ⟨G,⟨⟨_,hit 0⟩,?_,?_,?_,fun d => meet (.inl d),?_,?_⟩,hit 0⟩
  · rintro q ⟨n,le⟩
    exact le.2.1
  · rintro q ⟨n,le⟩ r g
    exact ⟨n,le.trans g⟩
  · rintro q ⟨n,h⟩ r ⟨m,g⟩
    exact ⟨_,hit (max n m),(chain n _ (le_max_left n m)).trans h,
      (chain m _ (le_max_right n m)).trans g⟩
  · intro s a
    obtain ⟨k,h,_⟩ := param s a
    rw [h]
    exact meet _
  · intro s a
    obtain ⟨k,_,h⟩ := param s a
    rw [h]
    exact meet _

variable {P} {G : Set M.obj}
theorem Generic.meets (h : Generic P G) {d : M.obj}
    (dense : ∀ p, P.valid p → ∃ q, M.mem q d ∧ Refines P q p) : ∃ p ∈ G, M.mem p d := by
  obtain ⟨p,hp,hp'|bad⟩ := h.ground d
  · exact ⟨p,hp,hp'⟩
  · obtain ⟨q,m,l⟩ := dense p (h.valid p hp)
    exact (bad q l m).elim

def randomOrder (laws : M.ZFC) {x b ν : M.obj} (pr : Probability M x b ν) : Order M where
  valid := Positive M b ν
  below := Stronger M ν
  refl := fun p _ => stronger_self laws pr p
  trans := fun {_ _ _} hp hq hr => stronger_trans laws pr hp.1 hq.1 hr.1

theorem random_filter (laws : M.ZFC) {x b ν : M.obj} (pr : Probability M x b ν)
    (h : Generic (randomOrder laws pr) G) : GroundFilter M b ν G := by
  refine ⟨h.nonempty,h.valid,fun p hp q v le => h.weaker p hp q ⟨h.valid p hp,v,le⟩,?_,?_⟩
  · intro p hp q hq
    obtain ⟨r,hr,lp,lq⟩ := h.directed p hp q hq
    exact ⟨r,hr,lp.2.2,lq.2.2⟩
  · intro d hd
    apply h.meets
    intro p v
    obtain ⟨q,hq,l⟩ := hd.2 p v
    exact ⟨q,hq,hd.1 q hq,v,l⟩

end IU11121.Forcing
