import TernarySections1636

/-! A coefficient is a Boolean partition indexed by the actual three
residues. All arithmetic is local on the joint partition. -/
noncomputable section
namespace IU.Model1636.Hosts.Ternary
open IU1632 IU1645 IU1633
abbrev D (A : Type) [CompleteBooleanAlgebra A] := Index A K
abbrev Y (A : Type) [CompleteBooleanAlgebra A] := ℕ → D A
variable {A : Type} [CompleteBooleanAlgebra A] {p q : A} {d e : D A} {i j : K}

theorem decideD (p : A) (x : D A) {b : A}
    (h : ∀ q ≤ p, ∀ i, q ≤ x.piece i → q ≤ b) : p ≤ b := by
  calc
    p = ⨆ i, p ⊓ x.piece i := by rw [← inf_iSup_eq,x.total,inf_top_eq]
    _ ≤ b := iSup_le fun i => h _ inf_le_left i inf_le_right

theorem extD {d e : D A} (he : (⊤ : A) ≤ d.agree e) : d = e :=
  (IU1631.agree_eq_top_iff _ _).mp (top_unique he)

theorem atD (h : p ≤ d.agree e) (he : p ≤ e.piece i) : p ≤ d.piece i := by
  rw [← Test.atom_at] at he ⊢
  exact Test.trans h he

theorem both (hd : p ≤ d.piece i) (he : p ≤ e.piece i) : p ≤ d.agree e :=
  le_iSup_of_le i (le_inf hd he)

theorem selfD (p : A) (j : K) : p ≤ (Test.atom j).piece j := by simp [Test.atom]
theorem opp (h : p ≤ d.agree e) : p ≤ e.agree d := h.trans_eq (d.agree_symm _)

instance digitZero : Zero (Index A K) := ⟨Test.atom 0⟩
instance digitAdd : Add (Index A K) :=
  ⟨fun a b => a.mix fun u => b.mix fun v => Test.atom (u+v)⟩
instance digitNeg : Neg (Index A K) := ⟨fun a => a+a⟩
theorem addD (hd : p ≤ d.piece i) (he : p ≤ e.piece j) :
    p ≤ (d+e).piece (i+j) := by
  rw [← Test.atom_at]
  exact Test.trans (hd.trans (d.mix_at (fun u => e.mix fun v => Test.atom (u+v)) i))
    (he.trans (e.mix_at (fun v => Test.atom (i+v)) j))

theorem third (x : D A) : x+x+x = 0 := by
  refine extD (decideD ⊤ x fun q _ k hk => ?_)
  have h := addD (addD hk hk) hk
  rw [show k+k+k = 0 from (show ∀ u : K, u+u+u=0 by decide) k,← Test.atom_at] at h
  exact h

instance digitGroup : AddCommGroup (Index A K) where
  add_assoc x y z := by
    refine extD (decideD ⊤ x fun q _ i hi => decideD q y fun b hq j hj =>
      decideD b z fun c hb k hk => ?_)
    have h := addD (addD ((hb.trans hq).trans hi) (hb.trans hj)) hk
    rw [add_assoc] at h
    exact both h (addD ((hb.trans hq).trans hi) (addD (hb.trans hj) hk))
  zero_add x := by
    refine extD (decideD ⊤ x fun b _ i hi => ?_)
    have h := addD (selfD b 0) hi
    rw [zero_add] at h
    exact both h hi
  add_zero x := by
    refine extD (decideD ⊤ x fun b _ i hi => ?_)
    have h := addD hi (selfD b 0)
    rw [add_zero] at h
    exact both h hi
  add_comm x y := by
    refine extD (decideD ⊤ x fun q _ i hi => decideD q y fun b hq j hj => ?_)
    have h := addD (hq.trans hi) hj
    rw [add_comm] at h
    exact both h (addD hj (hq.trans hi))
  neg := fun x => x+x
  neg_add_cancel := third
  nsmul := nsmulRec
  zsmul := zsmulRec

instance digitModule : Module K (Index A K) := AddCommGroup.zmodModule (n := 3) (by
  intro x; rw [show 3 = 2+1 from rfl,add_smul,two_smul,one_smul]; exact third x)

theorem addD_congr {a b c d : D A} (ha : p ≤ a.agree b) (hc : p ≤ c.agree d) :
    p ≤ (a+c).agree (b+d) := by
  refine decideD p b fun q hq i hi => decideD q d fun u hu j hj => ?_
  exact both (addD (atD ((hu.trans hq).trans ha) (hu.trans hi))
    (atD ((hu.trans hq).trans hc) hj)) (addD (hu.trans hi) hj)

def cutD (p : A) (x y : D A) :=
  (Test.switch p).mix (fun i => if i.down then x else y)
theorem onD (p : A) (x y : D A) : p ≤ (cutD p x y).agree x :=
  (Test.switch p).mix_at (fun i => if i.down then x else y) ⟨true⟩
theorem offD (p : A) (x y : D A) : pᶜ ≤ (cutD p x y).agree y :=
  (Test.switch p).mix_at (fun i => if i.down then x else y) ⟨false⟩

def mask (p : A) (x : Y A) : Y A := fun n => cutD p (x n) 0
theorem mask_add (p : A) (x y : Y A) : mask p (x+y) = mask p x + mask p y := by
  funext n
  refine extD (Pad.split p (inf_le_right.trans (Test.trans (onD _ _ _)
    (opp (addD_congr (onD p (x n) 0) (onD p (y n) 0))))) ?_)
  have h := addD_congr (offD p (x n) 0) (offD p (y n) 0)
  rw [zero_add] at h
  exact inf_le_right.trans (Test.trans (offD _ _ _) (opp h))

theorem mask_zero (p : A) : mask p 0 = 0 := by
  funext n
  exact extD (Pad.split p (inf_le_right.trans (onD _ _ _)) (inf_le_right.trans (offD _ _ _)))

theorem mask_iff {x y : Y A} : mask p x = mask p y ↔ ∀ n, p ≤ (x n).agree (y n) := by
  constructor
  · intro e n
    have h : p ≤ (mask p x n).agree (x n) := onD _ _ _
    rw [e] at h
    exact Test.trans (opp h) (onD _ _ _)
  · intro h
    funext n
    exact extD (Pad.split p (inf_le_right.trans (Test.trans (onD _ _ _)
      (Test.trans (h n) (opp (onD _ _ _)))))
      (inf_le_right.trans (Test.trans (offD _ _ _) (opp (offD _ _ _)))))

end IU.Model1636.Hosts.Ternary
