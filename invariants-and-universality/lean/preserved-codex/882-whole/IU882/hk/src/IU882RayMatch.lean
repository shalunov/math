import IU882RayLens
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Ray
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {o x y z w : Fn M}


def catchup (s j B : N M) := tab (lo B) (fun i => hi (lens s j (look B i)))
def matchOn (L s j w B : N M) := lo w ≤ lo B ∧
  ∀ i, L ≤ i → i < lo B →
    if i < lo w then look w i = lens s j (look B i) else lo (lens s j (look B i)) = s

theorem dCatch (s j : N M) (e : Num A a) :
    Num A (fun i => catchup s j (a i)) :=
  Num.tab e.lo (r:=fun i k => hi (lens s j (look (a i) k)))
    (dLens s j (e.up.look (Num.norm (V.last _)))).hi
theorem dMatch (L s j : N M) (e : Num A a) (k : Num A b) :
    D A (fun i => matchOn L s j (a i) (b i)) := by
  unfold matchOn
  have t (u v w : Prop) [Decidable u] : (if u then v else w) ↔ (u → v) ∧ (¬ u → w) := by by_cases l : u <;> simp [l]
  simp only [t]
  repeat' first | with_reducible apply dLens | fo7

variable {L s j B w₀ : N M}

theorem passive (h : matchOn L s j w₀ B) {i : N M} (u : legal i) (v : i ≠ j) (m : N M) :
    matchOn L s j w₀ (paint B i m) ∧ lo w₀ < lo (paint B i m) := by
  have t := llt h.1 (increase B i m)
  refine ⟨⟨.inr t,fun k e a => ?_⟩,t⟩
  rw [painted a]
  by_cases q : k < lo B
  · rw [ite_eq_left q]; exact h.2 _ e q
  · rw [ite_eq_right q]
    rw [ite_eq_right (show ¬ k < lo w₀ from fun r => q (tll r h.1))]
    exact foreign u v _ _

theorem active (h : matchOn L s j w₀ B) (u : legal j) (v : lo w₀ < lo B) (m : N M) :
    matchOn L s j (paint (paint w₀ s (catchup s j B)) (opp s) m) (paint B j m) := by
  let a := paint w₀ s (catchup s j B)
  have k : lo a = lo B := by
    unfold a catchup; rw [size_paint,stop,lo_tab,ite_eq_left v]
  have e : lo (paint a (opp s) m) = lo (paint B j m) := by
    rw [size_paint,size_paint,stop,stop,k]
  refine ⟨.inl e,fun i l d => ?_⟩
  have t : i < lo (paint a (opp s) m) := by rwa [e]
  change (if i < lo (paint a (opp s) m) then _ else _) 
  rw [ite_eq_left t,painted t,painted d,k]
  by_cases r : i < lo B
  · rw [ite_eq_left r,ite_eq_left r]
    have q : i < lo a := by rwa [k]
    have b := h.2 i l r
    unfold a at q ⊢
    rw [painted q]
    split
    next y => rwa [ite_eq_left y] at b
    next y =>
      rw [ite_eq_right y] at b
      have d' : look (catchup s j B) i = hi (lens s j (look B i)) :=
        look_tab (a:=fun t => hi (lens s j (look B t)))
          (graph_exists (by apply Num.hi; apply dLens; fw)) r
      rw [d']; exact (congrArg (fun x => cp x (hi (lens s j (look B i)))) b.symm).trans (split_all _)
  · rw [ite_eq_right r,ite_eq_right r,owned u]

def Triple (L s w₀ w₁ w₂ B : N M) :=
  matchOn L s 0 w₀ B ∧ lo w₀ < lo B ∧ matchOn L s 1 w₁ B ∧ matchOn L s (two M) w₂ B

def hop (s w₀ j B m : N M) := paint (paint w₀ s (catchup s j B)) (opp s) m
theorem together {w₁ w₂ : N M} (h : Triple L s w₀ w₁ w₂ B) (a b c : N M) :
    let B₁ := paint B 0 a
    let B₂ := paint B₁ 1 b
    let B₃ := paint B₂ (two M) c
    Triple L s (hop s w₀ 0 B a) (hop s w₁ 1 B₁ b) (hop s w₂ (two M) B₂ c) B₃ := by
  have i : legal (0 : N M) := .inl rfl
  have j' : legal (1 : N M) := .inr (.inl rfl)
  have k : legal (two M) := .inr (.inr rfl)
  obtain ⟨u,l,v,r⟩ := h
  have u₁ := active u i l a
  obtain ⟨v₁,v'⟩ := passive v i (Ne.symm nz) a
  have r₁ := (passive r i (Ne.symm two0) a).1
  have u₂ := (passive u₁ j' nz b).1
  have v₂ := active v₁ j' v' b
  obtain ⟨r₂,r'⟩ := passive r₁ j' (Ne.symm two1) b
  obtain ⟨u₃,f⟩ := passive u₂ k two0 c
  exact ⟨u₃,f,(passive v₂ k two1 c).1,active r₂ k r' c⟩
end IU882.Ray
