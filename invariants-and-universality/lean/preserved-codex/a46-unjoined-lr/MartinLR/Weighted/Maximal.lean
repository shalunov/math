import MartinLR.Weighted.Stopping
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {F G P : Real M → N M} {c₀ : Coins m}
variable {H : N M → Real M → Prop} {d₀ z₀ : N M}

def accept (c : Coins m) (n : N M) (H : N M → Real M → Prop) (r : Real M) (i : N M) :=
  i = c.width ∨ (n ≤ i ∧ H i r)
def first (c : Coins m) (n : N M) (H : N M → Real M → Prop) (r : Real M) :=
  minim (accept c n H r)
def ever (c : Coins m) (n : N M) (H : N M → Real M → Prop) (r : Real M) :=
  ∃ i, n ≤ i ∧ i ≤ c.width ∧ H i r

theorem acceptD (c : Coins m) (n : N M) (d : ChoiceDef M H) (r : Real M) :
    LocalPred M (accept c n H r) :=
  fun i => (i.eq (Num.const _)).or (((Num.const _).le i).and (d i (RV.const r)))
theorem everR (c : Coins m) (n : N M) (d : ChoiceDef M H) : Region M (ever c n H) := by
  intro Γ A y t
  let v := Num.norm (V.last A)
  exact D.exN (((Num.const _).le v).and ((v.le (Num.const _)).and (d v t.up)))
theorem first_spec (c : Coins m) (n : N M) (d : ChoiceDef M H) (r : Real M) :
    Machine.Smallest (accept c n H r) (first c n H r) :=
  min_spec (acceptD c n d r) ⟨_,.inl rfl⟩
theorem first_le (c : Coins m) (n : N M) (d : ChoiceDef M H) (r : Real M)
    (a : accept c n H r x) : first c n H r ≤ x :=
  (total _ _).resolve_right (fun h => (first_spec c n d r).2 x h a)

theorem first_stop (d : ChoiceDef M H) (a : ∀ i, Local i (H i)) (u : n ≤ c₀.width) :
    Stop c₀ n (first c₀ n H) := by
  have f (x y : Real M) (i : N M) (g : Agree x y i) :
      accept c₀ n H x i → accept c₀ n H y i :=
    fun h => h.imp id (fun l => ⟨l.1,a i _ _ g l.2⟩)
  constructor
  · intro Γ A r t
    let i := Num.norm (V.last A)
    exact minD (P:=fun z => accept c₀ n H (r z))
      ((i.eq (Num.const _)).or (((Num.const _).le i).and (d i t.up)))
  · intro r
    exact (first_spec c₀ n d r).1.elim (fun e => e.symm ▸ u) And.left
  · exact fun r => first_le _ _ d r (.inl rfl)
  intro i r s g e
  change first c₀ n H r = i at e
  have l := first_le c₀ n d s (f r s i g (e ▸ (first_spec c₀ n d r).1))
  have h := f s r _ (fun j v => (g j (tll v l)).symm) (first_spec c₀ n d s).1
  exact anti l (e ▸ first_le _ _ d _ h)

theorem first_hit (d : ChoiceDef M H) {r : Real M} (h : ever c₀ n H r) :
    H (first c₀ n H r) r := by
  rcases (first_spec c₀ n d r).1 with e|e
  · obtain ⟨i,a,b,t⟩ := h
    have l := first_le c₀ n d r (x:=i) (.inr ⟨a,t⟩)
    rw [anti l (ll b (.inl e.symm))]
    exact t
  exact e.2

theorem dot_le (c : Coins m) (f : Measured F) (g : Measured G) (p : Measured P)
    (e : ∀ x, F x ≤ G x) : dot c F P ≤ dot c G P :=
  mass_mono c (F:=fun x => times (F x) (P x)) (H:=fun x => times (G x) (P x))
    (fun x => timesD (f x) (p x)) (fun x => timesD (g x) (p x))
    fun x => Grid.scaled_mono (e x) _

/-- Conditional weak-type inequality from level n, with any nonnegative
weight P determined by the first n bits. The threshold is d₀/z₀. -/
theorem maximal (f : Measured F) (v : Window c₀.width F)
    (p : Measured P) (w : Window n P) (u : n ≤ c₀.width)
    (d : ChoiceDef M H) (a : ∀ i, Local i (H i))
    (q : ∀ i x, n ≤ i → i ≤ c₀.width → H i x → times m d₀ ≤ times z₀ (cond c₀ F i x)) :
    times d₀ (dot c₀ (ind (ever c₀ n H)) P) ≤ times z₀ (dot c₀ F P) := by
  have τ := first_stop d a u
  have f' : Measured (stopped c₀ (first c₀ n H) F) := stoppedM _ τ.internal f
  have e : Measured (ind (ever c₀ n H)) := indM (everR _ _ d)
  have h := dot_le c₀ (scaleM (times m d₀) e) (scaleM z₀ f') p (by
    intro x
    unfold scale ind
    split
    · rename_i l
      rw [times_one]
      exact q _ x (τ.starts x) (τ.ends x) (first_hit d l)
    rw [times_zero]
    exact zle _)
  rw [dot_scale _ _ e p,dot_scale _ _ f' p,stopping τ f v p w,
    Grid.chain z₀ m,times_comm z₀ m,←Grid.chain,←Grid.chain] at h
  exact cancel_cube c₀ h

variable {U : N M → Real M → N M} {J : N M → N M → Real M → Prop}

def encountered (c : Coins m) (n : N M) (J : N M → N M → Real M → Prop)
    (w : N M) := ind (ever c n (J w))
def unionWidth (c : Coins m) (n h : N M) (J : N M → N M → Real M → Prop) :=
  partialSum (encountered c n J) h

/-- Sum the maximal inequality over the word alphabet. Codes may be
padded with zero entries. The pointwise total is bounded by j*d₀. -/
theorem maximal_width (f : Scalar U) (v : ∀ i, i < h → Window c₀.width (U i))
    (p : Measured P) (w : Window n P) (u : n ≤ c₀.width)
    (e : Scalar (encountered c₀ n J))
    (d : ∀ i, ChoiceDef M (J i)) (a : ∀ i l, Local l (J i l))
    (q : ∀ i l x, i < h → n ≤ l → l ≤ c₀.width → J i l x →
      times m d₀ ≤ times z₀ (cond c₀ (U i) l x))
    (price : ∀ x, partialSum U h x ≤ s) :
    times d₀ (dot c₀ (unionWidth c₀ n h J) P) ≤ times z₀ (times s (Energy.mass c₀ P)) := by
  have k := dot_le c₀ (Scalar.row (sumD f) h) (constM s) p price
  rw [const_dot _ p s,dot_partial c₀ f p] at k
  have i : Inside (fun k => dot c₀ (encountered c₀ n J k) P) := graph_exists (dotScalar c₀ e p (Num.norm (V.root M)))
  have j : Inside (fun k => dot c₀ (U k) P) := graph_exists (dotScalar c₀ f p (Num.norm (V.root M)))
  apply ll _ (left_mono z₀ k)
  rw [unionWidth,dot_partial c₀ e p,←sigma_times _ i,←sigma_times _ j]
  exact sigma_mono (mult_in i _) (mult_in j _) fun w' l =>
    maximal (f.row _) (v w' l) p w u (d w') (a w') (fun b x => q w' b x l)

end MartinLR.Weighted
