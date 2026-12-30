import FirstJump.Majorants.Mean
/-! Two finite Fubini counts reduce the input to the original pointwise
trim cap in u at every m and seed. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal Computes Consumer Chart Listing.Lottery Listing.Lottery.Shift Listing.Lottery.Shift.Energy
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {X Y : Γ → Real M}
variable {m n x y z w a c h d l r s t p q : N M} {E b U Z α β : Real M} {f g : Fn M}

variable {P : Real M → Prop} {lev : Fn M}

theorem join_local {x y s t : Real M} (a : Agree x y n) (b : Agree s t n) :
    Agree (join x s) (join y t) (ev n) := by
  apply combine_agree
  · rwa [pair_join,pair_join]
  rwa [seed_join,seed_join]

theorem split_join (x : Real M) : join (pairPart x) (seedPart x) = x := by
  apply Real.by_bit
  intro i
  rcases parity i with ⟨j,rfl|rfl⟩
  · exact ((join_spec _ _ j).1).trans (pair_bit _ _)
  exact ((join_spec _ _ j).2).trans (seed_bit _ _)

theorem sum_cap (u : Inside f)
    (e : ∀ i, i < pow n → stretch (f i) a ≤ pow n) :
    stretch (sigma (pow n) f) a ≤ pow (ev n) := by
  rw [← power_left,← sigma_times _ u,ev,← pow_mul]
  exact sigma_mono (graph_exists (timesD (Num.const _) ((FnV.fixed u).call (Num.norm (V.root M)))))
    (inside_const _) (fun i h => by rw [power_left];exact e i h)

theorem fubini (p : Region M P) (l : Local (ev n) P)
    (X Y : Real M → Real M) (Z : Real M → Real M → Real M)
    (x : Transform X) (y : Transform Y)
    (z : ∀ {Γ : Type u} {A : Ctx M Γ} {U V : Γ → Real M}, RV A U → RV A V →
      RV A (fun i => Z (U i) (V i)))
    (r : ∀ t, Z (X t) (Y t) = t)
    (q : ∀ {t u v w}, Agree t u n → Agree v w n → Agree (Z t v) (Z u w) (ev n))
    (v : ∀ t, stretch (size (fun u => P (Z t u)) n) a ≤ pow n) :
    stretch (size P (ev n)) a ≤ pow (ev n) := by
  obtain ⟨c,e⟩ := coins_at n
  let R := fun i u => P (Z (point c i) u)
  let f := fun i => size (R i) n
  have d : SeqDef M (fun i => slice (R i) n) := by
    intro Γ A i j b h
    apply D.exR
    let t := RV.view (V.last A)
    exact (h.up.eq (cylD t (Num.const _))).and (p (z (pointD c b.up) t))
  have w : Inside f := graph_exists (countD (P:=fun i => slice (R (asN M i)) n)
    (d (Num.norm (V.root M)).up (Num.norm (V.last _))))
  have m := pile_card (n:=pow n) d w (fun i _ => size_card (P:=R i)
    (fun u => p (z (RV.const _) u)) _)
  apply ll _ (sum_cap w (n:=n) (fun i _ => v (point c i)))
  let J := fun i => cp (Grid.digit c (X (sample i))) (Cyl (Y (sample i)) n)
  have j : Inside J := by
    let t := sampleD (Num.norm (V.root M))
    exact graph_exists ((Grid.digitD c (x t)).cp (cylD (y t) (Num.const _)))
  apply stretch_mono
  apply (size_card p _).le m j
  · rintro _ ⟨t,rfl,b⟩
    let w := sample (Cyl t (ev n))
    have h := l t w (agreeCyl (sample_mem _)) b
    have u : Agree (X w) (point c (Grid.digit c (X w))) n := by
      have k := point_eq c (X w)
      rw [e] at k
      exact fun i r => (k i r).symm
    exact (pile_iff _ _ _).mpr ⟨(Grid.digit_get c _).1,Y w,rfl,l _ _
      (by have z₁ := q (v:=Y w) (w:=Y w) u (fun _ _ => rfl);rw [r] at z₁;exact z₁) h⟩
  intro i j s t k
  obtain ⟨d,h⟩ := cp_inj k
  have z₀ : Cyl (X (sample i)) n = Cyl (X (sample j)) n := by
    have l₁ := (Grid.digit_get c (X (sample i))).2
    have l₂ := (Grid.digit_get c (X (sample j))).2
    rw [d,e] at l₁
    rw [e] at l₂
    exact l₁.symm.trans l₂
  have y₀ := q (from_word z₀) (from_word h)
  rw [r,r] at y₀
  obtain ⟨a,b,_⟩ := s
  obtain ⟨u,v,_⟩ := t
  exact ((level_iff _ _).mp ⟨a,b⟩).trans ((cyl_eq y₀).trans ((level_iff _ _).mp ⟨u,v⟩).symm)

def Trim (E : Real M) (lev : Fn M) :=
  ∀ b g, Brackets g → Rounding.Cube g → ∀ h (m s : Real M) n,
    stretch (size (fun u => Trial E b (Chart.record g) h n (join (join m u) s)) n) (lev h) ≤ pow n

theorem budget_of_trim (u : Trim E lev) : Budget E lev := by
  intro b g v w h n
  let P := Trial E b (Chart.record g) h n
  have e : n ≤ ev (ev n) := ll (leP n n) (leP _ _)
  have r : Region M P := trialR _ _ _ _ _
  have l : Local n P := trialL _ _ _ _ _
  have j : stretch (size P (ev (ev n))) (lev h) ≤ pow (ev (ev n)) := by
    apply fubini r (l.upward e) seedPart pairPart (fun s x => join x s) seedD pairD
      (fun y x => x.join y) split_join (fun a b => join_local b a)
    intro s
    have c : Region M (fun x => P (join x s)) := fun x => r (x.join (RV.const _))
    have d : Local (ev n) (fun x => P (join x s)) :=
      fun _ _ t => l _ _ ((join_local t (fun _ _ => rfl)).mono e)
    exact fubini c d pairPart seedPart join pairD seedD (fun x y => x.join y)
      split_join (fun p q => join_local p q) (fun m => u b g v w h m s n)
  obtain ⟨t,y⟩ := apart e
  rw [y,size_scale r l,stretch_swap,pow,stretch_assoc] at j
  exact cancel_stretch j

end FirstJump.Majorants.Internal
