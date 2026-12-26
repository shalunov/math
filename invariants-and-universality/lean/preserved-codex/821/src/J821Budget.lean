import J821Levels
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

variable {P Q : N M → Prop} {m n k : N M}
def Embeds (P Q : N M → Prop) :=
  ∃ e : M.obj, (∀ u, P u → Q (val M e u)) ∧
    ∀ u v, P u → P v → val M e u = val M e v → u = v

theorem embeds_iff (a : Card P m) (b : Card Q n) : Embeds P Q ↔ m ≤ n := by
  constructor
  · rintro ⟨u,d,e⟩
    exact a.le b (fnVal M u) d e
  · intro l
    obtain ⟨u,h⟩ := a
    obtain ⟨v,k⟩ := b
    obtain ⟨e,r⟩ := (compose (fnVal M v) (index_in (fnVal M u) m)).repr
    refine ⟨e,?_⟩
    rw [← r]
    refine ⟨fun x p => k.has (tll (h.recovers p).1 l),fun x y p q s => ?_⟩
    have d := k.1 _ _ (tll (h.recovers p).1 l) (tll (h.recovers q).1 l) s
    exact (h.recovers p).2.symm.trans ((congrArg (val M u) d).trans (h.recovers q).2)

def charge (B : Real M) (j n : N M) := count (Hit B j n)

theorem chargeD (a : RV A x) (b : Num A i) (c : Num A j) :
    Num A (fun t => charge (x t) (i t) (j t)) :=
  countD (P:=fun t => Hit (x t) (i t) (j t))
    (hitD a.up b.up c.up (Num.norm (V.last _)))

theorem hit_pred (B : Real M) (j n : N M) : LocalPred M (Hit B j n) :=
  fun a => hitD (RV.const _) (Num.const _) (Num.const _) a
theorem hit_level {B : Real M} {j n w : N M} (h : Hit B j n w) : Level n w := by
  obtain ⟨a,rfl,_⟩ := h
  exact ⟨a,rfl⟩
theorem hit_count (B : Real M) (j n : N M) : Card (Hit B j n) (charge B j n) := by
  obtain ⟨k,e⟩ := (level_count n).bounded
  exact counted (hit_pred _ _ _) ⟨k,fun _ a => e _ (hit_level a)⟩

theorem charge_le (B : Real M) (j n : N M) : charge B j n ≤ pow n :=
  (hit_count B j n).subset (level_count n) (fun _ => hit_level)

/-- Read the injection in the open-code definition as the fair
finite-level cost. All four quantities are objects of the model. -/
theorem bound_iff (B : Real M) (j : N M) :
    Bound B j ↔ ∀ n, stretch (charge B j n) j ≤ pow n := by
  apply forall_congr'
  intro n
  exact embeds_iff (copy_count (hit_pred B j n) (hit_count B j n) j) (level_count n)

theorem small_iff (B : Real M) :
    Small B ↔ ∀ j n, stretch (charge B j n) j ≤ pow n :=
  forall_congr' (fun _ => bound_iff _ _)

theorem legal_iff (t j : N M) :
    Legal t j ↔ ∀ n, stretch (charge (finiteOpen t) j n) j ≤ pow n :=
  bound_iff _ _

theorem add_assoc (a b c : N M) : plus (plus a b) c = plus a (plus b c) := by
  apply D.ind (r:=fun i => plus (plus a b) i = plus a (plus b i)) _ _ _ c
  · fd
  · simp
  · intro i h; rw [ps,h,ps,ps]

theorem add_swap (a b c d : N M) :
    plus (plus a b) (plus c d) = plus (plus a c) (plus b d) := by
  rw [add_assoc,← add_assoc b,comm b c,add_assoc c,← add_assoc]

theorem sum_mono {i j k l : N M} (a : i ≤ j) (b : k ≤ l) :
    plus i k ≤ plus j l := ll (monoL k a) (monoR j b)

theorem stretch_add (a b n : N M) :
    stretch (plus a b) n = plus (stretch a n) (stretch b n) := by
  apply D.ind (r:=fun i =>
    stretch (plus a b) i = plus (stretch a i) (stretch b i)) _ _ _ n
  · unfold stretch ev; fx
  · simp
  · intro i e; rw [stretch_s,e,stretch_s,stretch_s,add_swap]

theorem stretch_assoc (a b c : N M) :
    stretch a (plus b c) = stretch (stretch a b) c := by
  apply D.ind (r:=fun i => stretch a (plus b i) = stretch (stretch a b) i) _ _ _ c
  · unfold stretch ev; fx
  · simp
  · intro i e; rw [ps,stretch_s,e,stretch_s]

theorem stretch_mono (n : N M) (h : m ≤ k) : stretch m n ≤ stretch k n := by
  apply D.ind (r:=fun i => stretch m i ≤ stretch k i) _ _ _ n
  · unfold stretch ev; fx
  · simpa
  · intro i a; rw [stretch_s,stretch_s]; exact sum_mono a a

theorem stretch_lt (n : N M) (h : m < k) : stretch m n < stretch k n := by
  apply D.ind (r:=fun i => stretch m i < stretch k i) _ _ _ n
  · unfold stretch ev; fx
  · simpa
  · intro i a
    rw [stretch_s,stretch_s]
    exact tll (strictR _ a) (monoL _ (.inr a))

theorem cancel_stretch (e : stretch m n ≤ stretch k n) : m ≤ k :=
  (total m k).resolve_right fun d => nlt e (stretch_lt n d)

@[simp] theorem zero_stretch (n : N M) : stretch 0 n = 0 := by
  apply D.ind (r:=fun i => stretch 0 i = 0) _ _ _ n
  · unfold stretch ev; fx
  · simp
  · intro i h; rw [stretch_s,h,p0]

theorem pow_pos (n : N M) : 0 < pow n := by
  have a := stretch_lt n (next 0)
  rw [zero_stretch] at a; exact a

end IU821FO

