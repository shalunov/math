import RR.ModelGrid

/-! A large failure charge forces a large one-bit increment on every
finer grid. Work at the even test index 2(k+2). The denominator stays
fixed during the telescoping argument, including at nonstandard stages. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Consumer
universe u
variable {M : Model.{u}}
open Classical Computes Listing Joint
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M}
variable {B R H L E : Real M} {p q : Op M} {n d k l C m : N M} {f : Fn M}

def Banked (f : Fn M) (C k i : N M) :=
  stretch (plus (stretch (f i) i) C) k ≤ stretch C i

theorem bankedD (g : Inside f) (C k : N M) (v : Num A i) :
    D A (fun z => Banked f C k (i z)) :=
  (stretchD ((stretchD ((FnV.fixed g).call v) v).add (Num.const C)) (Num.const k)).le
    (stretchD (Num.const _) v)

theorem banked_step (v : Banked f C k m)
    (h : stretch (f (S m)) (S m) ≤ plus (stretch (f m) (S m)) C) :
    Banked f C k (S m) := by
  unfold Banked
  rw [stretch_s C]
  apply ll _ (sum_mono v v)
  rw [← stretch_add,add_swap]
  apply stretch_mono
  apply ll (monoL C h)
  rw [stretch_s,add_assoc]
  exact refl _

theorem telescope (g : Inside f) (l : S k ≤ n) (a : stretch (f (S k)) (S k) ≤ C)
    (h : ∀ i, S k ≤ i → i < n → stretch (f (S i)) (S i) ≤ plus (stretch (f i) (S i)) C) :
    stretch (f n) k ≤ C := by
  have b : Banked f C k n := by
    apply D.ind (r:=fun i => S k ≤ i → i ≤ n → Banked f C k i) _ _ _ n l (refl _)
    · let t := Num.norm (V.root M)
      exact ((Num.const _).le t).imp ((t.le (Num.const _)).imp (bankedD g C k t))
    · intro e
      exact (lt0 _ (Sle.mp e)).elim
    intro i ih e t
    rcases e with e|e
    · rw [← e]
      unfold Banked
      rw [stretch_s C,← stretch_add]
      exact stretch_mono _ (monoL _ a)
    have y := Sle.mpr (ss.mp e)
    exact banked_step (ih y (ll (.inr (next _)) t)) (h i y (Sle.mp t))
  apply cancel_stretch (n:=n)
  rw [stretch_swap]
  exact ll (stretch_mono _ (leP _ _)) b

def Expensive (f : Fn M) (C l n : N M) :=
  ∃ i, l ≤ i ∧ i < n ∧ plus (stretch (f i) (S i)) C < stretch (f (S i)) (S i)

theorem excess (g : Inside f) (l : S k ≤ n) (a : stretch (f (S k)) (S k) ≤ C)
    (z : C < stretch (f n) k) : Expensive f C (S k) n := by
  apply Classical.byContradiction
  intro e
  exact nlt (telescope g l a (fun i y t => (total _ _).resolve_right
    (fun u => e ⟨i,y,t,u⟩))) z

def LargeStep (B R : Real M) (q p : Op M) (l n : N M) :=
  ∀ a f, Inside f → Lists (Level (plus n a)) (pow (plus n a)) f →
    Expensive (average B R q p f (ev l) n (plus n a)) (pow (plus (plus n a) n)) l n

theorem grid_obstruction (b : ∀ x, Budget (readings (pull q) B x))
    (c : Consistent p R)
    (v : ∀ x, stage H (ev (S k)) n x → S k ≤ n ∧ Timed B R q p (ev (S k)) n x)
    (z : pow n < stretch (charge H (ev (S k)) n) k) :
    S k ≤ n ∧ LargeStep B R q p (S k) n := by
  have t : S k ≤ n := by
    apply Classical.byContradiction
    intro bad
    have e : charge H (ev (S k)) n = 0 :=
      (Card.zero (P:=Hit H (ev (S k)) n)
        (fun _ ⟨x,_,u⟩ => bad (v x u).1)).value
    rw [e,zero_stretch] at z
    exact lt0 _ z
  refine ⟨t,fun a f g y => ?_⟩
  exact excess (average_in B R q p g _ _ _) t (average_start g _ _ _ b R p)
    (average_end g y c (fun x u => (v x u).2) z)

end RR.Internal.Consumer
