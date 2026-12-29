import RR.ModelParity
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


theorem alt_some (p : LocalPred M P) (h : alt n P) : ∃ i, i < n ∧ P i := by
  apply Classical.byContradiction
  intro t
  have e := Card.eq (tally_card p n) (Card.zero (fun i a => t ⟨i,a.2,a.1⟩))
  rw [alt,odd,e,← ev0,div_even,hi_cp] at h
  exact nz h.symm

theorem alt_one (p : LocalPred M P) (b : x < n) (h : ∀ i, i < n → (P i ↔ i = x)) :
    alt n P := by
  have e := Card.eq (tally_card p n) (Card.one (a:=x) (fun i =>
    ⟨fun a => (h _ a.2).mp a.1,fun y => by subst i;exact ⟨(h _ b).mpr rfl,b⟩⟩))
  rw [alt,odd,e,show (1:N M) = S (ev 0) by rw [ev0]; rfl,div_odd,hi_cp,ev0]
  rfl

theorem alt_two (p : LocalPred M P) (a : x < n) (b : y < n) (d : x ≠ y)
    (h : ∀ i, i < n → (P i ↔ i = x ∨ i = y)) : ¬alt n P := by
  have e : Card (fun i => P i ∧ i < n) (ev 1) := by
    apply (Card.one (a:=x) (P:=fun i => i = x) (fun _ => Iff.rfl)).add
      (Card.one (a:=y) (P:=fun i => i = y) (fun _ => Iff.rfl)) (fun _ u v => d (u.symm.trans v))
    intro i
    refine ⟨fun v => (h i v.2).mp v.1,fun v => ?_⟩
    have l : i < n := by rcases v with rfl|rfl <;> assumption
    exact ⟨(h _ l).mpr v,l⟩
  rw [alt,odd,Card.eq (tally_card p n) e,div_even,hi_cp]
  exact Ne.symm nz

theorem swapD (f : SeqDef M F) : SeqDef M (fun i j => F j i) := fun x y => f y x

theorem rowsD (f : SeqDef M F) (a : Num A i) (b : Num A j) :
    D A (fun z => alt (j z) (F (i z))) :=
  altD (T:=fun z => F (i z)) b (f a.up (Num.norm (V.last _)))

theorem alt_swap (f : SeqDef M F) (m n : N M) :
    alt m (fun x => alt n (F x)) ↔ alt n (fun y => alt m (fun x => F x y)) := by
  have u : LocalPred M (fun x => alt n (F x)) := fun x => rowsD f x (Num.const _)
  have v (j) : LocalPred M (fun y => alt j (fun x => F x y)) := fun y =>
    rowsD (F:=fun i j => F j i) (swapD f) y (Num.const _)
  apply D.ind (r:=fun m => alt m (fun x => alt n (F x)) ↔
    alt n (fun y => alt m (fun x => F x y))) _ _ _ m
  · let t := Num.norm (V.root M)
    let w := Num.norm (V.last (base M))
    exact (altD (T:=fun _ x => alt n (F x)) t (u w)).iff
      (altD (T:=fun z y => alt (asN M z) (fun x => F x y)) (A:=base M) (Num.const n)
        (rowsD (F:=fun i j => F j i) (swapD f) w t.up))
  · refine iff_of_false (alt_zero u) (fun h => ?_)
    obtain ⟨y,_,s⟩ := alt_some (v 0) h
    exact alt_zero (fun x => f x (Num.const y)) s
  intro i ih
  rw [alt_s u,ih,← alt_diff (v i) (f.row i)]
  apply alt_iff (fun j => (((v i) j).iff ((f.row i) j)).neg) (v (S i))
  exact fun j _ => (alt_s (P:=fun x => F x j) (fun x => f x (Num.const _)) _).symm

end RR.Internal.Cubical
