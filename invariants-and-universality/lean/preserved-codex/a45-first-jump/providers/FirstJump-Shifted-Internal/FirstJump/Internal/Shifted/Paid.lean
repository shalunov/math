import FirstJump.Internal.Shifted.SelectFamily
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open RR.Internal.Chart RR.Internal.Consumer Computes
variable {B b X Y r s t a c m : Real M} {n v k₀ : N M}


open IU8114.Oracle Listing.Lottery.Shift
variable {l : Γ → N M}

def Paid (X : Real M) (a n d : N M) :=
  stretch (size (Seen X (cp 0 a) n d) d) (S n) ≤ pow d

theorem seenVarD (h : RV A x) (a : Num A i) (n : Num A j) (d : Num A k) (r : RV A y) :
    D A (fun z => Seen (x z) (cp 0 (i z)) (j z) (k z) (y z)) := by
  have b := Joint.seen_check (O:=view M M.empty) ident.left ident.right.left
    ident.right.right.left ident.right.right.right.left ident.right.right.right.right
  have p : D A (fun z => Seen (sample (Cyl (x z) (k z))) (cp 0 (i z)) (j z) (k z)
      (sample (Cyl (y z) (k z)))) := by
    simpa only [lo_cp,hi_cp] using b.localPred ((cylD h d).cp (a.cp (n.cp (d.cp (cylD r d)))))
  apply p.congr
  intro z
  rw [← Joint.seen_local (agreeCyl (sample_mem (Cyl (x z) (k z))))]
  have u := agreeCyl (sample_mem (Cyl (y z) (k z)))
  exact ⟨seenL _ _ _ _ _ _ (fun i l => (u i l).symm),seenL _ _ _ _ _ _ u⟩

theorem paidD (h : RV A x) (a : Num A i) (n : Num A j) (d : Num A k) :
    D A (fun z => Paid (x z) (i z) (j z) (k z)) := by
  have u : Num A (fun z => size (Seen (x z) (cp 0 (i z)) (j z) (k z)) (k z)) := by
    apply countD (P:=fun z => slice (Seen (x z) (cp 0 (i z)) (j z) (k z)) (k z))
    apply D.exR
    let r := RV.view (V.last A.up)
    exact ((Num.norm (V.last A)).up.eq (cylD r d.up.up)).and
      (seenVarD h.up.up a.up.up n.up.up d.up.up r)
  exact (stretchD u n.s).le (stretchD (Num.const _) d)

def PaidBefore (X : Real M) (a n d : N M) (u : Real M) :=
  ∃ i, i ≤ d ∧ Paid X a n i ∧ Seen X (cp 0 a) n i u

theorem beforeD (X : Real M) (a n : N M) : ChoiceDef M (PaidBefore X a n) := by
  intro Γ A i x d u
  apply D.exN
  let t := Num.norm (V.last A)
  exact (t.le d.up).and ((paidD (RV.const _) (Num.const _) (Num.const _) t).and
    (seenD X (Num.const _) (Num.const _) t u.up))

theorem beforeL (X : Real M) (a n d : N M) : Local d (PaidBefore X a n d) :=
  fun _ _ h ⟨i,l,t,v⟩ => ⟨i,l,t,seenL _ _ _ _ _ _ (h.mono l) v⟩

theorem before_price (X : Real M) (a n d : N M) :
    Thin (PaidBefore X a n d) (S n) := by
  have p (k : N M) (u : Paid X a n k) : Thin (PaidBefore X a n k) (S n) :=
    (Reading.clopen_thin (seenR X (cp 0 a) n k) (seenL _ _ _ _) u).sub
      (fun _ ⟨_,l,_,g⟩ => seen_mono l g)
  apply D.ind (r:=fun k => Thin (PaidBefore X a n k) (S n)) _ _ _ d
  · exact thinD (beforeD X a n) (Num.norm (V.root M)) _
  · by_cases v : Paid X a n 0
    · exact p _ v
    exact empty_price (fun _ ⟨i,l,u,_⟩ => v (anti l (zle i) ▸ u)) _
  intro k h
  by_cases v : Paid X a n (S k)
  · exact p _ v
  apply h.sub
  rintro x ⟨j,l,u,t⟩
  exact ⟨j,ltS.mp (l.resolve_left fun e => v (e ▸ u)),u,t⟩

def trimmed (X : Real M) (a n : N M) (u : Real M) :=
  ∃ d, Paid X a n d ∧ Seen X (cp 0 a) n d u

theorem trimmed_price (X : Real M) (a n : N M) : Thin (trimmed X a n) (S n) := by
  have g : nested (PaidBefore X a n) :=
    fun l _ ⟨i,q,u,v⟩ => ⟨i,ll q l,u,v⟩
  exact (union_price (beforeD X a n) g (fun k => (beforeL X a n k).overt)
    (before_price X a n)).sub (fun _ ⟨d,p,t⟩ => ⟨d,d,refl _,p,t⟩)

theorem paid_all (a n : N M) (h : Thin (level X a n) (S n)) (d : N M) :
    Paid X a n d :=
  clopen_price (seenR X (cp 0 a) n d) (seenL _ _ _ _)
    (h.sub (fun _ u => (seen_iff ..).mpr ⟨d,u⟩))

end FirstJump.Internal.Shifted
