import IU8111Board

/-! Search for a finite stage from a computable mass name. No effective
modulus is part of the input. A larger stage can only improve the error. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace IU8111
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {t v : Γ → Fn M}

variable {o f g : Fn M} {U b : Real M}

theorem shiftPC (u : Computes o f) (v : Computes o g) :
    Computes o (fun n => stretch (f n) (g n)) :=
  Computes.loop (s:=fun _ _ r => ev r) v u
    (Computes.ident.right.right.add Computes.ident.right.right)

def first (U : Real M) (d : Fn M) (k : N M) := minim (Reaches U 0 k (d k))

theorem first_spec {d : Fn M} (e : ∀ i, Digit U i (d i)) (k : N M) :
    Machine.Smallest (Reaches U 0 k (d k)) (first U d k) :=
  min_spec (P:=Reaches U 0 k (d k))
    (fun u => reachesD (RV.const _) (Num.const _) (Num.const _) (Num.const _) u) (e k).1

theorem firstPC {d : Fn M} (c : Computes (bit b) (charge U 0))
    (h : Computes (bit b) d) (e : ∀ i, Digit U i (d i)) :
    Computes (bit b) (first U d) := by
  open Computes in
    have p := (shiftPC (h.ap ident.left) ident.right).cut
      (shiftPC (c.ap ident.right) ident.left)
    apply p.search
    intro i
    simp only [lo_cp,hi_cp,cut_le]
    exact ⟨(first_spec e i).1,fun j l q => (first_spec e i).2 j l ((cut_le _ _).mp q)⟩

/-- At each i we ask the digit search for the tail bound at the rate
for ban i+1. We need cofinality, but no monotonicity of the chosen stages. -/
def schedule (U : Real M) (d : Fn M) (k i : N M) :=
  plus i (first U d (rate k i))

theorem schedulePC {d : Fn M} (c : Computes (bit b) (charge U 0))
    (h : Computes (bit b) d) (e : ∀ i, Digit U i (d i)) (k : N M) :
    Computes (bit b) (schedule U d k) :=
  Computes.ident.add ((firstPC c h e).ap
    (((Computes.kon k).add Computes.ident.succ).add Computes.ident.succ))

theorem digit_tail {k m n j : N M} (h : Reaches U 0 k j m)
    (u : Cap U k (S j)) (l : m ≤ n) :
    stretch (size (Tail U 0 m n) n) k ≤ pow n := by
  have q : stretch j n ≤ stretch (size (stage U 0 m) n) k := by
    obtain ⟨t,rfl⟩ := apart l
    rw [size_scale (stageR _ _ _) (stageL _ _ _),stretch_swap,stretch_assoc]
    exact stretch_mono t h
  have r : charge U 0 n = plus (size (stage U 0 m) n) (size (Tail U 0 m n) n) := by
    apply size_add (T:=stage U 0 n) (stageR _ _ _) (tailR _ _ _ _)
      ((stageL _ _ _).upward l) (fun _ x y => y.2 x)
    intro a
    exact ⟨fun v => if z : stage U 0 m a then .inl z else .inr ⟨v,z⟩,
      fun v => v.elim (stage_mono l a) And.left⟩
  have w := u n
  rw [r,stretch_add,show S j = plus j 1 from by rw [show (1:N M) = S 0 from rfl,ps,p0],
    stretch_add] at w
  exact drop_add (ll (monoL _ q) w)

theorem tail_all {d : Fn M} (h : ∀ i, Digit U i (d i)) (k i n : N M) :
    Local n (Tail U 0 (schedule U d k i) n) ∧
    stretch (size (Tail U 0 (schedule U d k i) n) n) (rate k i) ≤ pow n := by
  let m := schedule U d k i
  rcases total m n with l|l
  · have r : first U d (rate k i) ≤ m := leQ _ _
    exact ⟨tailL U 0 l,digit_tail (reaches_later (first_spec h _).1 r) (h _).2 l⟩
  have z : ∀ r, ¬Tail U 0 m n r :=
    fun r a => a.2 (stage_mono (le_of_lt l) r a.1)
  refine ⟨fun r _ _ w => (z r w).elim,?_⟩
  have zero : size (Tail U 0 m n) n = 0 :=
    (Card.zero (P:=slice (Tail U 0 m n) n) (fun _ ⟨r,_,a⟩ => z r a)).value
  rw [zero,zero_stretch]
  exact zle _

/-- An exact stage mask, viewed as an open, costs no more than the
mass of the original open. -/
theorem initial_cap {a k n t : N M} (cap : Cap U k a)
    (e : ExactMask t n (stage U 0 n)) : Cap (finiteOpen t) k a := by
  intro j
  have r : ∀ w, Hit (finiteOpen t) 0 j w → Hit U 0 j w := by
    rintro _ ⟨x,rfl,w,l,m,c⟩
    have d := (e w).mp ((finiteOpen_mark _ _ _).mp m)
    obtain ⟨y,rfl,p⟩ := d
    rw [Cyl,lo_tab] at l
    exact ⟨_,rfl,stage_mono l x (stageL _ _ _ y x (agreeCyl c) p)⟩
  exact ll (stretch_mono _ ((hit_count _ _ _).subset (hit_count _ _ _) r)) (cap j)

end IU8111
