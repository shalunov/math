import RR.ModelGridPrice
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


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {τ : N M}
variable {o : Op M} {e : N M} {baseTape : Real M}

open Representation Joint
variable {B R T U X Y : Real M} {p₁ q₁ : Op M}

def event (B : Real M) (τ n h m x z : N M) :=
  stage (readings (pull (trim (reader M) n)) B
    (fill (sample (lo x)) (sample z) (S m) h)) (ev τ) n (sample (hi x))

theorem event_iff (B : Real M) (τ n h m x z : N M) :
    event B τ n h m x z ↔ ∃ w, lo w ≤ n ∧
      Brief (pull (reader M)) B (cp (ev τ) w) n
        (fill (sample (lo x)) (sample z) (S m) h) ∧ InCyl (sample (hi x)) w := by
  simp only [event,stage,Mark,← bit_one,readings,Consumer.listed,trim_pull]

theorem pref_seen (x h : N M) : Agree (sample (pref h x)) (sample x) h :=
  fun _ l => ((agreeCyl (sample_mem (Cyl (sample x) h))) _ l).symm

theorem fill_seen (u : n ≤ d) (v : n ≤ h) (r : h ≤ t) (c x z : N M) :
    Agree (fill (sample (pref d x)) (sample (pref h z)) c h)
      (fill (sample x) (sample z) c t) n := by
  intro i l
  have p (e : i = cp c (hi i)) : hi i < h := by
    have q : hi i ≤ i := ll (cpR _ _) (.inl e.symm)
    exact tll (llt q l) v
  rw [fill_spec,fill_spec]
  by_cases b : i = cp c (hi i)
  · have y : Rounding.slot c h i := ⟨b,p b⟩
    have q : Rounding.slot c t i := ⟨b,tll (p b) r⟩
    rw [ite_eq_left y,ite_eq_left q,pref_seen _ _ _ (p b)]
  rw [ite_eq_right (show ¬Rounding.slot c h i from fun t => b t.1),
    ite_eq_right (show ¬Rounding.slot c t i from fun t => b t.1),pref_seen _ _ _ (tll l u)]

theorem event_later (u : n ≤ d) (v : n ≤ h) (r : h ≤ t) (s : n ≤ l)
    (e : event B τ n h m (cp (pref d (lo x)) (pref n (hi x))) (pref h z)) :
    event B τ l t m x z := by
  rw [event_iff] at e ⊢
  simp only [lo_cp,hi_cp] at e
  obtain ⟨w,y,a,b⟩ := e
  exact ⟨w,ll y s,brief_transfer a s (fill_seen u v r _ _ _),b.transfer ((pref_seen _ _).mono y)⟩

theorem event_row (B : Real M) (f g : Fn M) (τ n h m i z : N M) :
    testRow B (trim (reader M) n) f g (ev τ) n m h i z ↔
      Level h z ∧ Level n (hi (g i)) ∧ event B τ n h m (plane f g i) z := by
  simp only [Rounding.testRow,event,plane,lo_cp,hi_cp]

end RR.Internal.Cubical
