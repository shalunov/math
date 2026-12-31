import MartinLR.Grid.Leaf
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule
variable {T : N M → Real M → Prop}
def initial (T : N M → Real M → Prop) (n : N M) (x : Real M) :=
  ∃ i, i < n ∧ T i x

theorem initialD (u : ChoiceDef M T) : ChoiceDef M (initial T) := by
  intro Γ A I X n x
  let i := Num.norm (V.last A)
  exact D.exN ((i.lt n.up).and (u i x.up))

theorem sectionR (u : ChoiceDef M T) (i : N M) : Region M (T i) :=
  fun x => u (Num.const _) x

theorem sizesD {I : Γ → N M} (u : ChoiceDef M T) (n : N M) (i : Num A I) :
    Num A (fun z => size (T (I z)) n) := by
  apply countD (P:=fun z => slice (T (I z)) n)
  apply D.exR
  let y := RV.view (V.last A.up)
  exact ((Num.norm (V.last A)).up.eq (cylD y (Num.const _))).and (u i.up.up y)

theorem sizes_in (u : ChoiceDef M T) (n : N M) :
    Inside (fun i => size (T i) n) := graph_exists (sizesD u n (Num.norm (V.root M)))

theorem empty_size {P : Real M → Prop} (h : ∀ x, ¬P x) (n : N M) : size P n = 0 :=
  (Card.zero (P:=slice P n) (fun _ ⟨x,_,v⟩ => h x v)).value

theorem initial_zero (T : N M → Real M → Prop) (m : N M) :
    size (initial T 0) m = 0 :=
  empty_size (fun _ ⟨i,h,_⟩ => lt0 i h) _

theorem initial_s (T : N M → Real M → Prop) (i : N M) (x : Real M) :
    initial T (S i) x ↔ initial T i x ∨ T i x := by
  constructor
  · rintro ⟨j,t,e⟩
    rcases ltS.mp t with rfl|u
    · exact Or.inr e
    exact Or.inl ⟨j,u,e⟩
  rintro (⟨j,t,e⟩ | e)
  · exact ⟨j,ltS.mpr (le_of_lt t),e⟩
  exact ⟨i,next _,e⟩

theorem initial_cost (u : ChoiceDef M T) (m n : N M) :
    size (initial T n) m ≤ sigma n (fun i => size (T i) m) := by
  have b := sizes_in u m
  apply D.ind (r:=fun n => size (initial T n) m ≤ sigma n (fun i => size (T i) m)) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (sizesD (initialD u) m i).le (sigmaD i (FnV.fixed b))
  · rw [initial_zero,sigma0 b]; exact refl _
  intro i ih
  rw [sigmaS b]
  apply ll _ (add_bound ih (refl _))
  have r : Region M (initial T i) := sectionR (initialD u) i
  have s : Region M (T i) := sectionR u i
  apply union_count (size_card (sectionR (initialD u) _) _)
    (size_card r _) (size_card s _) (slice_local r _) (slice_local s _)
  rintro w ⟨x,e,p⟩
  rcases (initial_s _ _ _).mp p with g|g
  · exact Or.inl ⟨x,e,g⟩
  exact Or.inr ⟨x,e,g⟩

theorem disjoint_sum (u : ChoiceDef M T)
    (l : ∀ i, i < n → Local m (T i))
    (d : ∀ i j, i < j → j < n → ∀ x, T i x → T j x → False) :
    sigma n (fun i => size (T i) m) = size (initial T n) m := by
  have b := sizes_in u m
  apply D.ind (r:=fun k => k ≤ n → sigma k (fun i => size (T i) m) =
    size (initial T k) m) _ _ _ n (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp ((sigmaD i (FnV.fixed b)).eq (sizesD (initialD u) m i))
  · intro _; rw [initial_zero,sigma0 b]
  intro i ih hi
  have p := Sle.mp hi
  rw [sigmaS b,ih (le_of_lt p)]
  symm
  apply size_add (sectionR (initialD u) i) (sectionR u i)
  · rintro x y e ⟨j,hj,g⟩
    exact ⟨j,hj,l _ (tll hj (le_of_lt p)) x y e g⟩
  · rintro x ⟨j,hj,g⟩ z
    exact d _ _ hj p _ g z
  exact initial_s _ _

theorem pack (u : ChoiceDef M T)
    (l : ∀ i, i < n → Local m (T i))
    (d : ∀ i j, i < j → j < n → ∀ x, T i x → T j x → False) :
    sigma n (fun i => size (T i) m) ≤ pow m :=
  ll (Or.inl (disjoint_sum u l d)) (size_le (sectionR (initialD u) _) _)

/-- Adding the final timely leaf may overshoot the threshold once. -/
theorem overshoot (v : Inside f) (a : ∀ i, i < n → t*f i ≤ q)
    (b : ∀ i, i < n → f i ≠ 0 → t*sigma i f < 4*q) :
    t*sigma n f ≤ 5*q := by
  apply D.ind (r:=fun i => i ≤ n → t*sigma i f ≤ 5*q) _ _ _ n (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp ((timesD (Num.const _) (sigmaD i (FnV.fixed v))).le
      (Num.const _))
  · intro _
    rw [sigma0 v,←mul_eq,times_zero]
    exact zle _
  intro i ih hi
  rw [sigmaS v]
  have e := Sle.mp hi
  by_cases k : f i = 0
  · rw [k,p0];exact ih (le_of_lt e)
  rw [←mul_eq t,times_add,mul_eq,mul_eq,plus_eq]
  exact ll (add_bound (le_of_lt (b i e k)) (a i e)) (Or.inl (by grind))

theorem timing_cost {P : N M → Real M → Prop} {J : N M → N M → Real M → Prop}
    (p : ChoiceDef M P) (l : ∀ i, i < n → Local m (P i))
    (d : ∀ i j, i < j → j < n → ∀ x, P i x → P j x → False)
    (u : ∀ i, i < n → ChoiceDef M (J i))
    (g : ChoiceDef M (fun i => initial (J i) k))
    (a : ∀ i, i < n → ∀ j, j < k → t*size (J i j) m ≤ size (P i) m)
    (b : ∀ i, i < n → ∀ j, j < k → (∃ x, J i j x) →
      t*sigma j (fun y => size (J i y) m) < 4*size (P i) m) :
    t * size (initial (fun i => initial (J i) k) n) m ≤ 5 * pow m := by
  apply ll (mul_lle _ (initial_cost g _ _))
  apply ll _ (mul_lle 5 (pack p l d))
  rw [←sum_lmul _ (sizes_in g _),←sum_lmul _ (sizes_in p _)]
  apply sigma_mono (fnProd (inside_const _) (sizes_in g _))
    (fnProd (inside_const _) (sizes_in p _))
  intro i hi
  apply ll (mul_lle _ (initial_cost (u i hi) _ _))
  apply overshoot (sizes_in (u i hi) _) (a i hi)
  intro j hj ne
  apply b i hi j hj
  apply Classical.byContradiction
  exact fun z => ne (empty_size (fun x h => z ⟨x,h⟩) _)
end Schedule

end MartinLR.Grid
