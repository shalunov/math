import LeastPredecessor.Internal.ReverseUpper
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

/-- The interface used here is equivalent to actual internal Turing reducibility. -/
theorem programs (x y : Real M) : TLe y x ↔ ∃ e, Runs e x y := by
  refine ⟨program_of_le,?_⟩
  rintro ⟨e,h⟩
  let P (i z : N M) := Verified x (lo z) ∧ Row (lo z) e i (hi z)
  have d : Check (bit x) (fun i => P (lo i) (hi i)) :=
    (verifiedPC x ident.right.left).both (rowPC ident.right.left (kon e) ident.left ident.right.right)
  have all (i : N M) : ∃ z, P i z := by
    obtain ⟨t,p,r⟩ := Implements.gives h i
    exact ⟨cp t (bit y i),by simp only [P,lo_cp,hi_cp];exact ⟨p,r⟩⟩
  obtain ⟨f,hf,q⟩ := choose_check (P:=P) d all
  exact hf.right.cong fun i => (Implements.read h (q i).1 (q i).2).symm

variable {X Y Z : Γ → Real M} {E I J K₀ H L Q T : Γ → N M}

theorem trialD (a : Num C E) (b : RV C X) (g : RV C Y) (k : Num C K₀)
    (h : Num C H) (z : RV C Z) :
    D C (fun v => trial (E v) (X v) (Y v) (K₀ v) (H v) (Z v)) := by
  apply D.allN
  let i := Num.norm (IU823FO.V.last C)
  apply D.imp (i.lt k.up)
  apply D.exN
  let t := Num.norm (IU823FO.V.last C.up)
  exact (t.lt h.up.up).and ((validD (b.join z).up.up t).and
    (rowD t a.up.up i.up (bitD g.up.up i.up)))

theorem trialSizeD (a : Num C E) (b : RV C X) (g : RV C Y) (k : Num C K₀)
    (h : Num C H) : Num C (fun v => size (trial (E v) (X v) (Y v) (K₀ v) (H v)) (H v)) := by
  apply countD (P:=fun v => slice (trial (E v) (X v) (Y v) (K₀ v) (H v)) (H v))
  apply D.exR
  let z := RV.view (IU823FO.V.last C.up)
  exact ((Num.norm (IU823FO.V.last C)).up.eq (cylD z h.up.up)).and
    (trialD a.up.up b.up.up g.up.up k.up.up h.up.up z)

theorem cheapD (a : Num C E) (b : RV C X) (l : Num C L) (q : Num C Q) :
    D C (fun v => cheap (E v) (X v) (L v) (Q v)) :=
  (stretchD (trialSizeD a b (sampleD q.hi) q.hi.lo q.lo) l).lt (stretchD (Num.const _) q.lo)

theorem requestD (g : RV C Y) (k : Num C K₀) (h : Num C H) :
    Num C (fun v => request (Y v) (K₀ v) (H v)) :=
  h.cp (cylD g k)

/-- Internal definability of sample membership with varying reverse length,
    deadline, forward bound, generic and sample. -/
theorem piecesD (e d g : N M) (A : Real M) (w : N M) (y : RV C Y)
    (k : Num C K₀) (q : Num C Q) (t : Num C T) (z : RV C Z) :
    D C (fun v => pieces e d g A (Y v) w (K₀ v) (Q v) (T v) (Z v)) := by
  have a := piecesPC e d g (TLe.refl A) (Digits.word ident.left) w
    ident.right.left ident.right.right.left ident.right.right.right.left ident.right.right.right.right
  apply (a.localPred ((cylD y t).cp (k.cp (q.cp (t.cp (cylD z (t.add (Num.const (lo w))))))))).congr
  intro v
  simp only [lo_cp,hi_cp]
  rw [← pieces_change (G:=Y v) (sample_agrees (Y v) (T v))]
  exact ⟨piecesL _ _ _ _ _ _ _ _ _ _ _ (flip (sample_agrees _ _)),
    piecesL _ _ _ _ _ _ _ _ _ _ _ (sample_agrees _ _)⟩

theorem enoughD (e d g : N M) (A : Real M) (w : N M) (y : RV C Y)
    (k : Num C K₀) (q : Num C Q) (t : Num C T) :
    D C (fun v => enough e d g A (Y v) w (K₀ v) (Q v) (T v)) := by
  have a := enoughPC e d g (TLe.refl A) (Digits.word ident.left) w
    ident.right.left ident.right.right.left ident.right.right.right
  apply (a.localPred ((cylD y t).cp (k.cp (q.cp t)))).congr
  intro v
  simp only [lo_cp,hi_cp,enough]
  rw [← pieces_change (G:=Y v) (sample_agrees (Y v) (T v))]

theorem price_eventually (e : N M) (hn : ¬TLe G B) (l : N M) :
    ∃ m, ∀ k, m ≤ k → ∀ h, cheap e B l (request G k h) := by
  obtain ⟨m,u⟩ := mass_vanishes e hn l
  refine ⟨m,fun k hk h => ?_⟩
  unfold cheap
  rw [request_event,show lo (request G k h) = h from lo_cp _ _]
  exact u k hk h

end LeastPredecessor.Internal
