import CohenAssembly.Forward
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenAssembly
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
open CohenInternal
open RR.Internal.Listing.Lottery.Shift
variable {a₀ b₀ u₀ p₀ : N M} {α β γ δ ε ζ η : Fn M}

def box (e d a : N M) (B G : Real M) (l w m c i t : N M) (x : Real M) :=
  lo c ≤ t ∧ finitePart (chart e d a B G l w m) c i t x

def largeAt (e d a : N M) (B G : Real M) (l w m c i t : N M) :=
  highAt (chart e d a B G l w m) c i t

def large (e d a : N M) (B G : Real M) (l w m c : N M) :=
  ∀ i, ∃ t, largeAt e d a B G l w m c i t

theorem boxL (e d a : N M) (B G : Real M) (l w m c i t : N M) :
    Local t (box e d a B G l w m c i t) :=
  fun _ _ b p => ⟨p.1,finiteL (chart_stages _ _ _ _ _ _ _ _) i p.1 _ _ b p.2⟩

theorem largeAt_iff (e d a : N M) (B G : Real M) (l w m c i t : N M) :
    largeAt e d a B G l w m c i t ↔
      lo c ≤ t ∧ pow t < stretch (size (box e d a B G l w m c i t) t) (quarter c) := by
  by_cases q : lo c ≤ t
  · have eq : box e d a B G l w m c i t = finitePart (chart e d a B G l w m) c i t := by
      funext z;simp [box,q]
    rw [eq];exact Iff.rfl
  simp [largeAt,highAt,q]

theorem largeAt_change (u : Agree B A t) (v : Agree G y t)
    (p : largeAt e d a₀ B G l w m k i t) : largeAt e d a₀ A y l w m k i t := by
  have b : finitePart (chart e d a₀ B G l w m) k i t =
      finitePart (chart e d a₀ A y l w m) k i t := by
    funext z
    exact propext ⟨fun ⟨a,q⟩ => ⟨a,fun j h => chart_change u v (same z _) (q j h)⟩,
      fun ⟨a,q⟩ => ⟨a,fun j h => chart_change (flip u) (flip v) (same z _) (q j h)⟩⟩
  unfold largeAt highAt at *
  rwa [b] at p

theorem largeAt_grow (p : largeAt e d a₀ B G l w m k i t) (q : t ≤ h) :
    largeAt e d a₀ B G l w m k i h :=
  high_grow (chart_stages _ _ _ _ _ _ _ _) p q

section
variable {X Y : N M → Real M}

theorem boxPC (e d a : N M) (b : Digits A X) (g : Digits A Y)
    (l : Computes (bit A) α) (w : Computes (bit A) β) (m : Computes (bit A) γ)
    (c : N M) (i : Computes (bit A) δ) (t : Computes (bit A) ε) (z : Computes (bit A) ζ) :
    Check (bit A) (fun j => box e d a (X j) (Y j) (α j) (β j) (γ j) c (δ j) (ε j) (sample (ζ j))) := by
  unfold box finitePart
  apply Check.both (Check.le (kon _) t)
  apply Check.both (inCylPC z (kon _))
  apply checkEvery _ i
  exact chartPC _ _ _ (b.pre ident.left) (g.pre ident.left) (l.ap ident.left) (w.ap ident.left)
    (m.ap ident.left) ident.right (t.ap ident.left) (Digits.word (z.ap ident.left))

theorem largeAtPC (e d a : N M) (b : Digits A X) (g : Digits A Y)
    (l : Computes (bit A) α) (w : Computes (bit A) β) (m : Computes (bit A) γ)
    (c : N M) (i : Computes (bit A) δ) (t : Computes (bit A) ε) :
    Check (bit A) (fun j => largeAt e d a (X j) (Y j) (α j) (β j) (γ j) c (δ j) (ε j)) := by
  have q := sizePC (P:=fun j => box e d a (X j) (Y j) (α j) (β j) (γ j) c (δ j) (ε j))
    t (fun _ => boxL _ _ _ _ _ _ _ _ _ _ _)
    (boxPC _ _ _ (b.pre ident.left) (g.pre ident.left) (l.ap ident.left) (w.ap ident.left)
      (m.ap ident.left) c (i.ap ident.left) (t.ap ident.left) ident.right)
  exact ((Check.le (kon (lo c)) t).both (Check.lt (shiftPC (kon 1) t)
    (shiftPC q (kon (quarter c))))).congr fun _ => (largeAt_iff _ _ _ _ _ _ _ _ _ _ _).symm

end

variable {X Y Z : Γ → Real M} {I J K₀ H L Q T : Γ → N M} {p : N M}

theorem largeAtD (e d a : N M) (B : Real M) (c : N M) (g : RV C X)
    (l : Num C L) (w : Num C Q) (m : Num C K₀) (i : Num C I) (t : Num C T) :
    D C (fun j => largeAt e d a B (X j) (L j) (Q j) (K₀ j) c (I j) (T j)) := by
  have h := largeAtPC e d a (Digits.fixed (TLe.refl B)) (Digits.word ident.left)
    ident.right.left ident.right.right.left ident.right.right.right.left c
    ident.right.right.right.right.left ident.right.right.right.right.right
  apply (h.localPred ((cylD g t).cp (l.cp (w.cp (m.cp (i.cp t)))))).congr
  intro z
  simp only [lo_cp,hi_cp]
  exact ⟨largeAt_change (same _ _) (flip (sample_agrees _ _)),
    largeAt_change (same _ _) (sample_agrees _ _)⟩

theorem returnsD (e d a : N M) (B G : Real M) (x : RV C X)
    (l : Num C L) (w : Num C Q) (m : Num C K₀) :
    D C (fun j => returns e d a B G (L j) (Q j) (K₀ j) (X j)) := by
  apply D.congr _ fun _ => chart_iff _ _ _ _ _ _ _ _ _
  apply D.allN;apply D.exN
  let i := (Num.norm (IU823FO.V.last C)).up
  let t := Num.norm (IU823FO.V.last C.up)
  have h := chartPC e d a (Digits.fixed (join_l B G)) (Digits.fixed (join_r B G))
    ident.left ident.right.left ident.right.right.left ident.right.right.right.left
    ident.right.right.right.right.left (Digits.word ident.right.right.right.right.right)
  apply (h.localPred (l.up.up.cp (w.up.up.cp (m.up.up.cp (i.cp (t.cp (cylD x.up.up t))))))).congr
  intro z
  simp only [lo_cp,hi_cp]
  exact ⟨chart_change (same _ _) (same _ _) (flip (sample_agrees _ _)),
    chart_change (same _ _) (same _ _) (sample_agrees _ _)⟩

end CohenAssembly
