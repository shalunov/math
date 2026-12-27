import IUS73Fusion
/-! The limit mask is itself internal. Each of its rows is eventually
zero, although every program has been tested against a high-row tail. -/
open IU16410 IU823FO IU881 IU821FO IU873 Classical
noncomputable section
namespace IU873Support
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x y z : Γ → Real M}
variable {I a H : M.obj} {b : Real M}

variable (W C : Real M) (k₀ w₀ : N M)
local notation "w" => chain W C k₀ w₀

def diagonal := tape (M:=M) (fun i => bit (unword (w (S i))) i)
local notation "diag" => diagonal W C k₀ w₀

theorem diagonal_bit (i : N M) : bit diag i = bit (unword (w (S i))) i := by
  let j := Num.norm (V.root M)
  have d : Inside (fun i => bit (unword (w (S i))) i) :=
    graph_exists (bitD (unwordD (chainD W C k₀ w₀ j.s)) j)
  rw [diagonal,d.bit_tape,bit_bool]

theorem fixed_prefix (p i : N M) (l : i < lo (w p)) :
    bit diag i = bit (unword (w p)) i := by
  rw [diagonal_bit]
  rcases total p (S i) with h|h
  · exact (chain_after W C k₀ w₀ p _ i l h).2
  exact (chain_after W C k₀ w₀ (S i) p i
    (tll (next _) (chain_length _ _ _ _ _)) (.inr h)).2.symm

theorem row_finite (i j : N M) (l : lo (w (S i)) ≤ j) :
    ¬ M.mem (cp i j).v (diag).v := by
  let t := cp i j
  have b := ll l (cpR i j)
  have inv (q : N M) :
      S i ≤ q → t < lo (w q) → bit (unword (w q)) t = 0 := by
    apply D.ind (r:=fun u => S i ≤ u → t < lo (w u) → bit (unword (w u)) t = 0) _ _ _ q
    · let u := Num.norm (V.root M)
      let v := chainD W C k₀ w₀ u
      exact ((Num.const _).le u).imp (((Num.const t).lt v.lo).imp
        ((bitD (unwordD v) (Num.const _)).eq (Num.const _)))
    · exact fun h => (lt0 _ (Sle.mp h)).elim
    intro u ih h e
    rw [chain_next _ _ _ _ _ _ e,proposal_bit]
    rcases h with z|z
    · rw [← injS z] at e
      exact (nlt b e).elim
    have s := ltS.mp z
    split
    next a => exact ih s a
    rw [show lo t = i from lo_cp _ _,ite_eq_right (fun v =>
      ir i (tll (Sle.mp s) (ll (chain_length _ _ _ _ _) v)))]
  intro h
  have g := bit_one.mpr h
  rw [diagonal_bit] at g
  exact nz (g.symm.trans (inv (S t) (monoS (cpL _ _))
    (tll (next _) (chain_length _ _ _ _ _))))

theorem diagonal_equal (I a H : M.obj) (t : Real M) : EqualOn I a H (diag).v t := by
  have e : vector M I a (arrayTape t) = vector M I a (pairMix (diag).v t) := by
    apply maps_ext (vector_maps _ _ _) (vector_maps _ _ _)
    intro j h
    rw [vector_get a _ h,vector_get a _ h]
    let i := asN M j
    apply joined_equal _ _ _ (lo (w (S i)))
    intro n l
    rw [row_sample,row_sample,Slots.sample_bit,Slots.sample_bit,pairMix,mix_bit]
    exact (ite_eq_right (row_finite W C k₀ w₀ i n l)).symm
  unfold EqualOn output
  rw [e]

theorem diagonal_cost (ad : AD M) (v : Labels I a H W C)
    (bad : ¬∃ n, Full I a H (high n)) (p : N M) :
    Thin (fun t => ¬away W C p (diag).v t) (plus k₀ (S p)) := by
  have h : ¬Full I a H (proposal (w p)).v :=
    fun g => bad ⟨_,shrink ad g (contains_high _)⟩
  have u : budget W C p (plus k₀ (S p)) (proposal (w p)).v (spanN W C k₀ p (w p)) :=
    (min_spec (P:=budget W C p (plus k₀ (S p)) (proposal (w p)).v)
      (fun n => budgetD _ _ (Num.const _) (Num.const _) (V.const _) n)
      (budget_exists ad v h _ _)).1
  apply budget_transfer u
  intro i l
  have e : i < lo (w (S p)) := by rw [grow_length]; exact tll l (leQ _ _)
  rw [← bit_one,← bit_one,fixed_prefix _ _ _ _ _ _ e,chain_next _ _ _ _ _ _ e]
end IU873Support
