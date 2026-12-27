import IU873Laws
/-! Finite votes for a fixed parameter computed on a positive piece.
The candidate j stores both the proposed value and the stage. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU873.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 4800
variable {o : Fn M} {a b c d e f g : Fn M}
variable {Γ : Type u} {A : Ctx M Γ} {i j k t v w : Γ → N M} {x : Γ → Real M}

def report (B : Real M) (p i v m : N M) (a : Real M) := Found (join B a) p i v m

theorem reportD (B : Real M) (p i v : N M) : ChoiceDef M (report B p i v) :=
  fun m a => foundD (IU881.joinV (RV.const B) a) (Num.const _) (Num.const _) (Num.const _) m

theorem reportL (B : Real M) (p i v m : N M) : Local m (report B p i v m) := by
  intro a b l h
  apply found_local _ _ _ _ _ _ _ h
  intro t u
  rcases parity t with ⟨k,rfl|rfl⟩
  · exact (join_spec _ _ _).1.trans (join_spec _ _ _).1.symm
  exact (join_spec _ _ _).2.trans ((l k (llt (leP k k) (trans (next _) u))).trans
    (join_spec _ _ _).2.symm)

theorem report_mono (B : Real M) (p i v : N M) {m n : N M} (l : m ≤ n) (a) :
    report B p i v m a → report B p i v n a :=
  fun ⟨t,h,e⟩ => ⟨t,tll h l,e⟩

variable {W B r : Real M} {p i v m n τ : N M}
theorem uniform_report (h : ∀ a, ¬ OpenAt W 0 a → ∀ i, padded (join B a) p i = bit r i)
    (i n : N M) : ∃ m, n ≤ m ∧ ∀ a, stage W 0 m a ∨ report B p i (bit r i) m a := by
  let F := fun m a => stage W 0 m a ∨ report B p i (bit r i) m a
  have d : ChoiceDef M F := fun m a =>
    (stageD (RV.const _) (Num.const _) m a).or (reportD B p i (bit r i) m a)
  have l (m) : Local m (F m) := fun a b u =>
    Or.imp (stageL W _ _ a b u) (reportL B p i (bit r i) m a b u)
  have u {m n} (v : m ≤ n) (a) : F m a → F n a :=
    Or.imp (stage_mono v a) (report_mono _ _ _ _ v a)
  have c (a) : ∃ m, F m a := by
    by_cases x : OpenAt W 0 a
    · obtain ⟨k,t⟩ := (covered _ _ _).mp x
      exact ⟨k,.inl t⟩
    have e := h a x i
    have b := pad_binary e
    rw [padded,ite_eq_left b] at e
    exact ⟨S (first (join B a) p i),.inr
      ((found_iff _ _ _ _ _).mpr ⟨b _ (refl _),next _,e⟩)⟩
  obtain ⟨k,t⟩ := compact_test d l (fun g => u g) c
  exact ⟨plus n k,leP _ _,fun a => u (leQ _ _) a (t a)⟩

def backing (B : Real M) (p τ i v m : N M) (a : Real M) :=
  lo τ ≤ m ∧ InCyl a τ ∧ report B p i v m a

theorem backingL (B : Real M) (p τ i v m : N M) : Local m (backing B p τ i v m) :=
  fun a b h t => ⟨t.1,t.2.1.transfer (h.mono t.1),reportL _ _ _ _ _ a b h t.2.2⟩
theorem backingR (B : Real M) (p τ i v m : N M) : Region M (backing B p τ i v m) :=
  fun a => ((Num.const _).le (Num.const _)).and ((inCylD a (Num.const _)).and
    (reportD _ _ _ _ (Num.const _) a))

def strength (B : Real M) (p τ i v m : N M) := size (backing B p τ i v m) m

theorem strength_comp (B : Real M) (p τ : N M) (u : Computes (bit B) a)
    (t : Computes (bit B) b) (z : Computes (bit B) c) :
    Computes (bit B) (fun j => strength B p τ (a j) (b j) (c j)) := by
  apply uniform_size (P:=fun j => backing B p τ (a j) (b j) (c j)) z (fun _ => backingL _ _ _ _ _ _)
  let w := z.ap Computes.ident.left
  apply Check.and (Check.le (Computes.kon _) w)
  apply Check.and
  · apply Check.all (Computes.kon _)
    exact Check.eq (query_word Computes.ident.right)
      (((Computes.kon τ).look Computes.ident.right).bool)
  exact check_found (query_join B (query_word Computes.ident.right) (Computes.self (bitIn B)))
    (Computes.kon p) (u.ap Computes.ident.left) (t.ap Computes.ident.left) w

def Win (B : Real M) (p τ i j : N M) :=
  lo τ ≤ hi j ∧ pow (hi j) < stretch (strength B p τ i (lo j) (hi j)) (S (lo τ))

theorem win_check (B : Real M) (p τ : N M) :
    Check (bit B) (fun j => Win B p τ (lo j) (hi j)) := by
  open Computes in
    exact (Check.le (kon _) ident.right.right).and (Check.lt
      (comp_scale (kon 1) ident.right.right) (comp_scale
        (strength_comp B p τ ident.left ident.right.left ident.right.right) (kon _)))

end IU873.Machine
