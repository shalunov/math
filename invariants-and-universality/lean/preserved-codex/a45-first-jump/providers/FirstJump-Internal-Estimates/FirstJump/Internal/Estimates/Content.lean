import FirstJump.Internal.Estimates.Selector

/-! A closed upper bound on outer content is expressed through internal
open covers and their finite charges. Approximation errors are removed
in the model's own order. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open Dyad IU8111 RR.Internal

def vol (P : Real M → Prop) (n : N M) : Dyad M := ⟨size P n,n⟩

def Ceiling (P : Real M → Prop) (v : Dyad M) :=
  ∀ k, ∃ E : Real M, (∀ x, P x → OpenAt E 0 x) ∧
    ∀ d, (⟨charge E 0 d,d⟩ : Dyad M) ≤ v + unit k

variable {P Q U V : Real M → Prop} {h n : N M} {a b : Dyad M}

theorem ceiling_cap (h : ∀ k : N M, ∃ E : Real M, (∀ x, P x → OpenAt E 0 x) ∧
    Cap E (plus a.exp k) (plus (stretch a.num k) (pow a.exp))) :
    Ceiling P a := by
  intro k
  obtain ⟨E,u,v⟩ := h k
  exact ⟨E,u,v⟩

theorem vol_scale (d : Region M P) (t : Local n P) (m : N M) :
    (vol P n).At (plus n m) (size P (plus n m)) := by
  rw [size_scale d t]
  exact (own (vol P n)).up m

theorem vol_union (d : Region M P) (e : Region M U) (f : Region M V)
    (l : Local n P) (g : n ≤ h) (r : ∀ x, P x → U x ∨ V x) :
    vol P n ≤ vol U h + vol V h := by
  obtain ⟨j,rfl⟩ := apart g
  apply ((vol_scale d l j).le ((own (vol U _)).add (own (vol V _)))).mpr
  apply union_count (size_card d _) (size_card e _) (size_card f _) (slice_local e _) (slice_local f _)
  rintro _ ⟨x,rfl,v⟩
  exact (r x v).imp (fun p => ⟨x,rfl,p⟩) (fun p => ⟨x,rfl,p⟩)

theorem compact_union {E B : Real M} {j k : N M} (d : Region M P) (l : Local n P)
    (u : ∀ x, P x → OpenAt E j x ∨ OpenAt B k x) :
    ∃ m, n ≤ m ∧ ∀ x, P x → stage E j m x ∨ stage B k m x := by
  let H := fun i x => n ≤ i ∧ (P x → stage E j i x ∨ stage B k i x)
  have z : ChoiceDef M H := fun i x => ((Num.const _).le i).and
    ((d x).imp ((stageD (RV.const _) (Num.const _) i x).or
      (stageD (RV.const _) (Num.const _) i x)))
  have loc (i) : Local i (H i) := fun x y h t => ⟨t.1,fun p =>
    (t.2 (l y x (fun b r => (h _ (tll r t.1)).symm) p)).imp
      (stageL _ _ _ _ _ h) (stageL _ _ _ _ _ h)⟩
  have r (x) : ∃ i, H i x := by
    by_cases p : P x
    · rcases u x p with v|v
      · obtain ⟨i,q⟩ := (covered E x j).mp v
        exact ⟨plus n i,leP _ _,fun _ => .inl (stage_mono (leQ _ _) _ q)⟩
      obtain ⟨i,q⟩ := (covered B x k).mp v
      exact ⟨plus n i,leP _ _,fun _ => .inr (stage_mono (leQ _ _) _ q)⟩
    exact ⟨n,refl _,fun g => (p g).elim⟩
  obtain ⟨m,y⟩ := bounded_stage z loc
    (fun _ _ s x v => ⟨ll v.1 s,fun p =>
      (v.2 p).imp (stage_mono s x) (stage_mono s x)⟩) r
  exact ⟨m,(y (IU823FO.view M M.empty)).1,fun x => (y x).2⟩

theorem close_le (h : ∀ k, a ≤ b + unit k) : a ≤ b := by
  apply (total' a b).resolve_right
  intro e
  obtain ⟨i,g⟩ := gap e
  exact not_lt (h i) g

theorem cap_ae (d : Region M P) (l : Local n P) (u : Ceiling Q a)
    (e : NullSet (fun x => P x ∧ ¬Q x)) : vol P n ≤ a := by
  apply close_le
  intro k
  obtain ⟨E,g,q⟩ := u (S k)
  obtain ⟨B,h,f⟩ := e (S k)
  have c : ∀ x, P x → OpenAt E 0 x ∨ OpenAt B (S k) x :=
    fun x p => if t : Q x then .inl (g x t) else .inr (f x ⟨p,t⟩)
  obtain ⟨m,y,r⟩ := compact_union d l c
  have v : vol (stage E 0 m) m ≤ a + unit (S k) := q m
  have w : vol (stage B (S k) m) m ≤ unit (S k) := (bound_iff _ _).mp h m
  exact le_le (vol_union d (stageR _ _ _) (stageR _ _ _) l y r) (le_le (mono v w)
    (le_le (assoc _ _ _) (mono (le_self _) (two_halves k))))

end FirstJump.Internal.Estimates
