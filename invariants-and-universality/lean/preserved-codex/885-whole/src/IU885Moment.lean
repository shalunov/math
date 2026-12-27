import IU885Flip

/-! Double count ordered pairs of weighted copies with equal signs.
Twice the coincidence count is the constant square plus the squared imbalance. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

variable {J K T D E S U V A B i j x y : M}

theorem upper (k : KFin J) (l : KFin K) (q : Sub T (prod J K))
    (u : Amount M) (h : ∀ i, i ∈ₘ J → ∀ S, Slice T i S → card S ≤ u)
    (e : Aligned J T E) :
    2 * card E ≤ card (power J) * (card T * card T) + card (power J) * (u * card T) := by
  have kt := Column.k_subset (k.product l) q
  obtain ⟨D,d,w,b⟩ := diagonal l kt q u h
  obtain ⟨F,f,r,t⟩ := flip_rows k.power (kt.product kt) e.1
  have main : Way ∅ₘ (2*card F)
      (card (power J) * card (prod T T) + card (power J) * card D) := by
    refine by_bonus (kt.product kt) k.power f d ?_
    intro z hz S s
    obtain ⟨x,y,hx,hy,rfl⟩ := prod_elim hz
    obtain ⟨i,a,hi,_,rfl⟩ := prod_elim (q _ hx)
    obtain ⟨j,c,_,_,rfl⟩ := prod_elim (q _ hy)
    have g : ∀ U, U ∈ₘ S ↔ U ∈ₘ power J ∧ (i ∈ₘ U ↔ j ∈ₘ U) := by
      intro U
      rw [s,r,e.2,and_iff_right hx,and_iff_right hy,color_op,color_op]
    rw [←edge_iff,w,and_iff_right hx,and_iff_right hy,same_op]
    constructor
    · exact fun ne => ⟨fun _ => (half k hi ne g).le,fun a => (a rfl).elim⟩
    · rintro rfl
      have eq : S = power J := ZF.ext fun U => (g U).trans (and_iff_left Iff.rfl)
      rw [eq,two_mul]
      exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩
  rw [t,times_card kt kt] at main
  exact (main.1 rfl).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left b (card _).nonneg))

def Pieces (U T A B : M) :=
  (∀ x, x ∈ₘ A ↔ x ∈ₘ T ∧ Colored U x) ∧ (∀ x, x ∈ₘ B ↔ x ∈ₘ T ∧ ¬ Colored U x)

theorem pieces (U T : M) : ∃ A B, Pieces U T A B := by
  obtain ⟨A,h⟩ := separation T (Colored U) (by iu884_formula)
  obtain ⟨B,k⟩ := separation T (fun x => ¬ Colored U x) (by iu884_formula)
  exact ⟨A,B,h,k⟩

theorem Pieces.unique {A' B' : M} (s : Pieces U T A B) (r : Pieces U T A' B') :
    A = A' ∧ B = B' := ⟨ZF.ext fun x => (s.1 x).trans (r.1 x).symm,
      ZF.ext fun x => (s.2 x).trans (r.2 x).symm⟩

theorem Pieces.count (k : KFin T) (s : Pieces U T A B) :
    KFin A ∧ KFin B ∧ card T = card A + card B := by
  have a := Column.k_subset k (U:=A) (fun _ h => ((s.1 _).mp h).1)
  have b := Column.k_subset k (U:=B) (fun _ h => ((s.2 _).mp h).1)
  refine ⟨a,b,sum_card a b (fun i p q => ((s.2 _).mp q).2 ((s.1 _).mp p).2) ?_⟩
  intro x
  rw [s.1,s.2]
  tauto

theorem square_count (k : KFin T) (e : Aligned J T E) (t : U ∈ₘ power J)
    (v : Slice E U S) (s : Pieces U T A B) :
    card S = card A * card A + card B * card B := by
  obtain ⟨a,b,_⟩ := s.count k
  have z : Cup (prod A A) (prod B B) S := by
    intro p
    have hp : p ∈ₘ S ∨ p ∈ₘ prod A A ∨ p ∈ₘ prod B B → ∃ x y, p = op x y := by
      intro h
      rcases h with l|l|l
      · obtain ⟨x,y,_,_,g⟩ := prod_elim (v.sub e.1 _ l)
        exact ⟨x,y,g⟩
      · obtain ⟨x,y,_,_,g⟩ := prod_elim l
        exact ⟨x,y,g⟩
      · obtain ⟨x,y,_,_,g⟩ := prod_elim l
        exact ⟨x,y,g⟩
    by_cases m : p ∈ₘ S ∨ p ∈ₘ prod A A ∨ p ∈ₘ prod B B
    · obtain ⟨x,y,rfl⟩ := hp m
      rw [v,e.2,op_mem,op_mem,s.1,s.1,s.2,s.2]
      tauto
    · tauto
  have d : ∀ p, p ∈ₘ prod A A → ¬p ∈ₘ prod B B := by
    intro p u w
    obtain ⟨x,y,g,_,rfl⟩ := prod_elim u
    exact ((s.2 x).mp (op_mem.mp w).1).2 ((s.1 x).mp g).2
  rw [sum_card (a.product a) (b.product b) d z,times_card a a,times_card b b]

theorem square_le (a b : Amount M) :
    (a+b)*(a+b) ≤ 2*(a*a+b*b) := by
  have go : ∀ i j : Amount M, i < j → (i+j)*(i+j) ≤ 2*(i*i+j*j) := by
    intro i j h
    obtain ⟨d,_,rfl⟩ := Num.delta h
    calc
      _ ≤ (i+(i+d))*(i+(i+d))+d*d := le_add_of_nonneg_right (d*d).nonneg
      _ = _ := by ring
  rcases lt_trichotomy a b with h|rfl|h
  · exact go a b h
  · exact le_of_eq (by ring)
  · rw [add_comm a,add_comm (a*a)]
    exact go b a h

theorem square_penalty {a b s : Amount M} (h : a+s < b) :
    (a+b)*(a+b)+s*s ≤ 2*(a*a+b*b) := by
  obtain ⟨d,_,rfl⟩ := Num.delta h
  calc
    _ ≤ (a+(a+s+d))*(a+(a+s+d))+(s+d)*(s+d) :=
      add_le_add le_rfl (mul_le_mul (le_add_of_nonneg_right d.nonneg)
        (le_add_of_nonneg_right d.nonneg) s.nonneg (s+d).nonneg)
    _ = _ := by ring

