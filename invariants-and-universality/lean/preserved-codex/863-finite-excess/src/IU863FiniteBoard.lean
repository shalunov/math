import IU863LevelError
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Vote
open Masking Prefix
variable {U a b r s : Real M} {n h k m l t : N M}

/-- Each bit in an internally finite table is queried at a numerical
index. No real-valued parameter is part of the board. -/
def Out (A t : N M) (a : Real M) := look A (Cyl a t) = 0
def Accept (D t i : N M) (a b : Real M) :=
  look D (cp i (cp (Cyl a t) (Cyl b t))) = 0

theorem word_for {P : N M → Prop} (p : LocalPred M P) (m : N M) :
    ∃ w, ∀ i, i < m → (look w i = 0 ↔ P i) := by
  have u : Inside (fun i => Search.sign M (P i)) :=
    graph_exists (Num.cond (p (Num.norm (V.root _))) (Num.const _) (Num.const _))
  exact ⟨tab m (fun i => Search.sign M (P i)),fun i d => by
    rw [look_tab u d]; exact Search.sign_iff _⟩

theorem out_word (U : Real M) (k : N M) (e : n ≤ t) :
    ∃ A, ∀ a, Out A t a ↔ stage U k n a := by
  obtain ⟨m,v⟩ := (level_count t).bounded
  obtain ⟨A,u⟩ := word_for (slice_local (stageR U k n) t) m
  refine ⟨A,fun a => ?_⟩
  rw [Out,u _ (v _ ⟨a,rfl⟩)]
  exact ⟨from_slice ((stageL _ _ _).upward e),fun g => ⟨a,rfl,g⟩⟩

theorem accept_word (d : ∀ i, i ≤ n → Width U k h i t) :
    ∃ D, ∀ i, i ≤ n → ∀ a b, Accept D t i a b ↔ Pass U k h i a b := by
  obtain ⟨m,v⟩ := (level_count t).bounded
  let P := fun p => Pass U k h (lo p) (unword (lo (hi p))) (unword (hi (hi p)))
  have g : LocalPred M P := fun x =>
    passD _ _ _ x.lo (unwordD x.hi.lo) (unwordD x.hi.hi)
  obtain ⟨D,y⟩ := word_for g (cp (S n) (cp m m))
  refine ⟨D,fun i l a b => ?_⟩
  have u (a) : Cyl a t < m := v _ ⟨a,rfl⟩
  have e : cp (Cyl a t) (Cyl b t) < cp m m :=
    cp_lt (tll (strictR _ (u b)) (monoL _ (.inr (u a))))
  have f : cp i (cp (Cyl a t) (Cyl b t)) < cp (S n) (cp m m) :=
    cp_lt (tll (strictR _ e) (monoL _ (.inr (ltS.mpr l))))
  rw [Accept,y _ f]
  simp only [P,lo_cp,hi_cp]
  have z (a : Real M) : Agree a (unword (Cyl a t)) t :=
    agreeCyl (unword_cyl (Cyl a t))
  exact ⟨d i l _ _ _ _ (back (z _)) (back (z _)),d i l _ _ _ _ (z _) (z _)⟩

/-- A board consists of two binary lookup tables at a common even
prefix length t. To test the rule it suffices to consider prefixes of
length l. Every child at width t is determined by such a prefix. -/
def Rule (h n t l A D : N M) :=
  t ≤ l ∧
  (∀ j, j < ev h → ∀ a b : Real M, Agree a b l → Agree (move j a) (move j b) t) ∧
  (∀ a b, Level t a → Level t b → Accept D t 0 (unword a) (unword b)) ∧
    ∀ i, i < n → ∀ a b, Level l a → Level l b →
      ¬Out A t (unword a) → ¬Out A t (unword b) →
      Many h (fun j => Accept D t i (move j (unword a)) (move j (unword b))) →
        Accept D t (S i) (unword a) (unword b)

def Miss (D t n : N M) (a : Real M) := ¬Accept D t n a (mask a)
def Excess (M : Model.{u}) (h k : N M) :=
  ∃ n m l A D : N M, Rule h n (ev m) l A D ∧
    stretch (size (Out A (ev m)) (ev m)) (S (S (S (S k)))) ≤ pow (ev m) ∧
    pow (ev m) < stretch (size (Miss D (ev m) n) (ev m)) (S (S (S 0)))

theorem make_rule {A D : N M}
    (v : ∀ a, Out A t a ↔ stage U k n a)
    (d : ∀ i, i ≤ n → ∀ a b, Accept D t i a b ↔ Pass U k h i a b) :
    ∃ l, Rule h n t l A D := by
  obtain ⟨l,g⟩ := move_modulus (ev h) t
  refine ⟨cp l t,cpR _ _,fun j e a b u => g _ e _ _ (u.mono (cpL _ _)),
    fun a b _ _ => (d _ (zle _) _ _).mpr pass_zero,?_⟩
  intro i w a b _ _ p q x
  refine (d _ (Sle.mpr w) _ _).mpr (pass_next.mpr ⟨?_,?_,?_⟩)
  · exact fun e => p ((v _).mpr (stage_mono (.inr w) _ e))
  · exact fun e => q ((v _).mpr (stage_mono (.inr w) _ e))
  exact x.map (fun _ _ e => (d _ (.inr w) _ _).mp e)

end Vote

end IU863.Labels
end
