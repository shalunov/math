import MartinLR.Hyp.Interpreter
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Hyp
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

variable {o K : Real M} {R : N M → N M → Prop} {δ ρ : Fn M}

variable {K' : Γ → N M}
theorem queryD (a : Num A I) (b : Num A J) (c : Num A K') (e : N M) :
    Num A (fun z => query e (I z) (J z) (K' z)) :=
  (Num.const e).cp (((Num.const e).cp (a.cp b)).cp c)

/-- One self-supplied program parameter, verified by induction in the
model, including at rows with no uniformly chosen list of predecessors. -/
theorem interpret (ho : Well o) (hk : Well K) (a : TLe x y) (b : TLe o y)
    (d : RelD M R) (c : Computes (bit y) δ)
    (state : ∀ w i, R w i → Dom K w ∧ Dom o i)
    (step : ∀ w i j, R w i → Lt o j i → Lt K (δ (cp w j)) w ∧ R (δ (cp w j)) j) :
    ∃ e, ∀ w i, R w i → ∀ n,
      bit (columns K y) (cp w (query e w i n)) = bit (columns o x) (cp i n) := by
  obtain ⟨e,p⟩ := compiler (simulateU a b c)
  let P := fun w => ∀ i, R w i → ∀ n,
    bit (columns K y) (cp w (query e w i n)) = bit (columns o x) (cp i n)
  have de : LocalPred M P := by
    intro Γ A I w
    let i := Num.norm (V.last A)
    let n := Num.norm (V.last A.up)
    apply D.allN; apply D.imp (d w.up i); apply D.allN
    exact (bitD (RV.const _) (w.up.up.cp (queryD w.up.up i.up n e))).eq
      (bitD (RV.const _) (i.up.cp n))
  suffices q : ∀ w, Dom K w → P w from ⟨e,fun w i t => q w (state w i t).1 i t⟩
  apply hk.ind (P:=P) de
  intro w hw ih i t n
  rw [correct hk y w hw,correct ho x i (state w i t).2]
  apply p (lower K (columns K y) w) (parameter e w i) (join x (lower o (columns o x) i))
  intro j
  rcases parity j with ⟨j,rfl|rfl⟩
  · exact (read_even _ _ _ _ _ _ _ _).trans (join_spec _ _ j).1.symm
  refine Eq.trans ?_ (join_spec x (lower o (columns o x) i) j).2.symm
  have h : simulate x o δ (lower K (columns K y) w)
      (cp (parameter e w i) (S (ev j))) = 1 ↔ bit (lower o (columns o x) i) j = 1 := by
    rw [read_odd,lower_iff,lo_cp,lower_iff]
    apply and_congr_right
    intro v
    obtain ⟨l,r⟩ := step w i (lo j) t v
    rw [ih _ l _ r,RR.Internal.Listing.Lottery.Shift.full_pair]
    exact and_iff_right l
  have u : simulate x o δ (lower K (columns K y) w)
      (cp (parameter e w i) (S (ev j))) = 0 ∨
      simulate x o δ (lower K (columns K y) w) (cp (parameter e w i) (S (ev j))) = 1 := by
    simp only [simulate,direct,hi_cp,div_odd,ite_eq_right nz]
    split
    · exact .inl rfl
    unfold bit; split <;> simp
  rcases u with u|u
  · have r : bit (lower o (columns o x) i) j ≠ 1 :=
      fun v => nz ((h.mpr v).symm.trans u)
    rw [u]
    unfold bit at r ⊢
    split
    · exact (r (ite_eq_left (by assumption))).elim
    rfl
  exact u.trans (h.mp u).symm

open Computes in
theorem transport (ho : Well o) (hk : Well K) (a : TLe x y) (b : TLe o y)
    (d : RelD M R) (c : Computes (bit y) δ) (g : Computes (bit y) ρ)
    (state : ∀ w i, R w i → Dom K w ∧ Dom o i)
    (step : ∀ w i j, R w i → Lt o j i → Lt K (δ (cp w j)) w ∧ R (δ (cp w j)) j)
    (root : ∀ i, Dom o i → R (ρ i) i)
    (U : Real M) (avail : ∀ i, Dom o i → ∀ n, bit U (cp (ρ i) n) = bit (columns K y) (cp (ρ i) n)) :
    TLe (hierarchy o x) (join y U) := by
  obtain ⟨e,h⟩ := interpret (R:=R) ho hk a b d c state step
  have p := join_l y U
  have hρ := (Computes.trans p g).ap ident.left
  have q := Check.eq ((Computes.trans p b).ap ((kon 0).pair ident.left)) (kon 1)
  have r := Check.eq (Computes.ap (join_r y U)
    (hρ.pair (queryPC (kon e) hρ ident.left ident.right))) (kon 1)
  apply join_le (a.trans p)
  apply read_tape
  apply (q.both r).congr
  intro n
  change Dom o (lo n) ∧ bit U (cp (ρ (lo n)) (query e (ρ (lo n)) (lo n) (hi n))) = 1 ↔ _
  by_cases u : Dom o (lo n)
  · rw [avail _ u,h _ _ (root _ u),RR.Internal.Listing.Lottery.Shift.full_pair]
    exact and_iff_right u
  exact iff_of_false (fun v => u v.1) (fun v => u ((columns_iff _ _ _).mp v).1)

theorem hierarchy_mono (h : Well o) (a : TLe x y) (b : TLe o y) :
    TLe (hierarchy o x) (hierarchy o y) := by
  let R := fun w i => w = i ∧ Dom o i
  apply transport (R:=R) (δ:=hi) (ρ:=id) h h a b
    (fun i j => (i.eq j).and (domD (RV.const _) j)) Computes.ident.right Computes.ident
    _ _ _ _ (fun _ _ _ => rfl)
  · rintro _ i ⟨rfl,p⟩;exact ⟨p,p⟩
  · rintro _ i j ⟨rfl,_⟩ l
    rw [hi_cp]
    exact ⟨l,rfl,(h.1.1 _ _ l).1⟩
  exact fun _ p => ⟨rfl,p⟩

end MartinLR.Hyp
