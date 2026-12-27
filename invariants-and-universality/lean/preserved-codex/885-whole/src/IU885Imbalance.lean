import IU885Moment

/-! One sign word simultaneously controls an internally finite bank.
The bad-pair relation is defined by a first-order membership formula. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

variable {J K T D E S U A B I R i : M} {s u : Amount M}

def Bad (s T U : M) := ∃ A B a b x y, Pieces U T A B ∧ SizeAt A a ∧ SizeAt B b ∧
  IU845.Add ωₘ a s x ∧ IU845.Add ωₘ b s y ∧ (x ∈ₘ b ∨ y ∈ₘ a)

theorem bad_iff (k : KFin T) (p : Pieces U T A B) :
    Bad s.val T U ↔ card A+s < card B ∨ card B+s < card A := by
  obtain ⟨a,b,_⟩ := p.count k
  constructor
  · rintro ⟨C,F,i,j,x,y,q,m,n,h,g,z⟩
    obtain ⟨rfl,rfl⟩ := q.unique p
    obtain rfl := (sizeAt a).mp m
    obtain rfl := (sizeAt b).mp n
    obtain rfl := add_at.mp h
    obtain rfl := add_at.mp g
    exact z
  · exact fun z => ⟨_,_,_,_,_,_,p,(sizeAt a).mpr rfl,(sizeAt b).mpr rfl,
      add_at.mpr rfl,add_at.mpr rfl,z⟩

theorem variance (k : KFin J) (l : KFin K) (q : Sub T (prod J K))
    (h : ∀ i, i ∈ₘ J → ∀ S, Slice T i S → card S ≤ u)
    (b : ∀ U, U ∈ₘ D ↔ U ∈ₘ power J ∧ Bad s.val T U) :
    s*s * card D ≤ card (power J) * (u*card T) := by
  have kt := Column.k_subset (k.product l) q
  obtain ⟨E,e⟩ := aligned J T
  have g : Sub D (power J) := fun _ t => ((b _).mp t).1
  have z : Way (ωₘ : M) (2*card E)
      (card T * card T * card (power J) + s*s * card D) := by
    refine by_bonus k.power (kt.product kt) e.1 g ?_
    intro U hu S r
    obtain ⟨A,B,p⟩ := pieces U T
    have a := (p.count kt).2.2
    rw [square_count kt e hu r p,a]
    have ne : (ωₘ : M) ≠ ∅ₘ := fun h' => zero _ (h' ▸ (zero_nat (M:=M)))
    refine ⟨fun _ => ⟨fun t => (ne t).elim,fun _ => square_le _ _⟩,
      fun w => ⟨fun t => (ne t).elim,fun _ => ?_⟩⟩
    rcases (bad_iff kt p).mp ((b _).mp w).2 with y|y
    · exact square_penalty y
    · rw [add_comm (card A),add_comm (card A * card A)]
      exact square_penalty y
  have ne : (ωₘ : M) ≠ ∅ₘ := fun h' => zero _ (h' ▸ (zero_nat (M:=M)))
  have p := (z.2 ne).trans (upper k l q u h e)
  rw [mul_comm (card T * card T)] at p
  exact le_of_add_le_add_left p

def Table (I R J K : M) (u s : Amount M) :=
  ∀ i, i ∈ₘ I → ∃ T, edge R i T ∧ (∀ T', edge R i T' → T' = T) ∧
    Sub T (prod J K) ∧ (∀ j, j ∈ₘ J → ∀ S, Slice T j S → card S ≤ u) ∧
      (card I+1)*(u*card T) ≤ s*s

theorem simultaneous (m : KFin I) (k : KFin J) (l : KFin K) (pos : 0 < s)
    (r : Table I R J K u s) :
    ∃ U, U ∈ₘ power J ∧ ∀ i, i ∈ₘ I → ∀ T, edge R i T → ¬ Bad s.val T U := by
  obtain ⟨E,e,w⟩ := relation I (power J)
    (fun i U => ∃ T, edge R i T ∧ Bad s.val T U) (by iu884_formula)
  have bound : Way ∅ₘ ((card I+1)*card E) (card (power J)*card I) := by
    refine by_row m k.power e ?_
    intro i hi D d
    obtain ⟨T,t,g,q,h,b⟩ := r i hi
    have v : ∀ U, U ∈ₘ D ↔ U ∈ₘ power J ∧ Bad s.val T U := by
      intro U
      rw [d,w,and_iff_right hi]
      exact and_congr_right fun _ => ⟨fun ⟨T',y,p⟩ => g T' y ▸ p, fun p => ⟨T,t,p⟩⟩
    refine ⟨fun _ => ?_,fun a => (a rfl).elim⟩
    apply le_of_mul_le_mul_left _ (mul_pos pos pos)
    calc
      _ = (card I+1)*(s*s * card D) := by ring
      _ ≤ (card I+1)*(card (power J)*(u*card T)) :=
        mul_le_mul_of_nonneg_left (variance k l q h v) (card I+1).nonneg
      _ = (card I+1)*(u*card T)*card (power J) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right b (card _).nonneg
  by_contra miss
  obtain ⟨F,f,b,t⟩ := flip_rows m k.power e
  have low : Way (ωₘ : M) (1*card F) (1*card (power J)) := by
    refine by_row k.power m f ?_
    intro U h S a
    have z : ∃ i, i ∈ₘ S := by
      by_contra no
      exact miss ⟨U,h,fun i hi T y p => no ⟨i,(a _).mpr
        ((b _ _).mpr ((w _ _).mpr ⟨hi,h,T,y,p⟩))⟩⟩
    obtain ⟨i,hi⟩ := z
    have v := Column.k_subset m (a.sub f)
    refine ⟨fun ne => (zero _ (ne ▸ (zero_nat (M:=M)))).elim,fun _ => ?_⟩
    rw [one_mul]
    rw [←(singleton i).2]
    exact card_le v (fun j e' => ((pair_spec.mp e').elim id id : j = i).symm ▸ hi)
  have n := low.2 (fun ne => zero _ (ne ▸ (zero_nat (M:=M))))
  rw [one_mul,one_mul,t] at n
  have p := (mul_le_mul_of_nonneg_left n (card I+1).nonneg).trans (bound.1 rfl)
  rw [add_mul,one_mul,mul_comm (card I)] at p
  exact (not_lt_of_ge p) (lt_add_of_pos_right _ (card_pos k.power
    (power_spec.mpr (empty_sub J))))

