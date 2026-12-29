import RR.ModelCubeGuide
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

variable {Z B U V : Real M}

def Offer (Z B : Real M) (e t j w : N M) :=
  Covered Z w j ∧ BoundAt B (coordinate (slot e w)) 0 (S 1) (S t)

def quoteRow (e w : N M) := cp (cp e w) (only 0)

def Guard (Z B U : Real M) (m i w : N M) :=
  let P := Offer Z B (hi i) (S (precision m)) (lo i)
  (¬∃ v, P v) ∨ Mark U (quoteRow (hi i) (minim P)) w

def Priced (Z B U : Real M) (m : N M) (V : Real M) :=
  ∀ i w, Mark V i w ↔ Guard Z B U m i w

theorem offerD (Z B : Real M) (t : N M) (a : Num A i) (b : Num A j) (c : Num A k) :
    D A (fun z => Offer Z B (i z) t (j z) (k z)) := by
  have r := (covered_test ident.left ident.right).definition (c.cp b) (RV.const Z)
  simp only [lo_cp,hi_cp] at r
  have u := (FnV.fixed (comparePC (M:=M) (coordinatePC (slotPC ident.left ident.right))
    (kon 0) (kon (S 1)) (kon (S t))).1).call (a.cp c)
  simp only [lo_cp,hi_cp] at u
  exact r.and ((bitD (RV.const _) u).eq (Num.const _))

theorem guard_def (Z B U : Real M) (m : N M) : SeqDef M (Guard Z B U m) := by
  intro Γ A i j a b
  have r := offerD Z B (S (precision m)) a.hi.up a.lo.up (Num.norm (V.last A))
  have s := minD (P:=fun z => Offer Z B (hi (i z)) (S (precision m)) (lo (i z))) r
  exact (D.exN r).neg.or (markD (RV.const _) ((a.hi.cp s).cp (Num.const _)) b)

theorem priced_exists (Z B U : Real M) (m : N M) : ∃ V, Priced Z B U m V :=
  mark_set (Guard Z B U m)
    (guard_def _ _ _ _ (Num.norm (V.root M)).lo (Num.norm (V.root M)).hi)

theorem guard_price (s : Priced Z (law baseTape U) U m V)
    (c : Affordable Z (law baseTape U) e (S (precision m)) n) (r : N M) :
    stretch (charge V (cp n e) r) (plus (precision m) (S 1)) ≤ stretch (S 1) r := by
  let P := Offer Z (law baseTape U) e (S (precision m)) n
  have d : LocalPred M P := fun t => offerD _ _ _ (Num.const _) (Num.const _) t
  have o : ∃ w, P w := c
  have b := (min_spec d o).1.2
  have y : charge V (cp n e) r = charge U (quoteRow e (minim P)) r := by
    unfold charge
    apply congrArg count
    funext w
    apply propext
    have a (x) : Mark V (cp n e) x ↔ Mark U (quoteRow e (minim P)) x := by
      rw [s,Guard,lo_cp,hi_cp]
      exact or_iff_right (not_not.mpr o)
    simp only [Hit,a]
  rw [y,ps,show plus (precision m) 1 = S (precision m) from (as_succ _).symm]
  exact upper_sound (k:=quoteRow e (minim P)) b r

theorem guard_full (s : Priced Z B U m V) (u : ¬Affordable Z B e (S (precision m)) n) :
    charge V (cp n e) 0 = pow 0 := by
  have h : Hit V (cp n e) 0 = Level 0 := by
    funext w
    apply propext
    refine ⟨hit_level,?_⟩
    rintro ⟨x,rfl⟩
    refine ⟨x,rfl,Cyl x 0,by rw [Cyl,lo_tab];exact refl _,?_,own _ _⟩
    rw [s,Guard,lo_cp,hi_cp]
    exact .inl u
  rw [charge,h]
  exact Card.value (level_count _)

theorem guard_necessary (s : Priced Z B U m V) (v : Radius.Ceiling V l n (plus (precision m) p) a)
    (b : a < pow p) : Common Z B l (S (precision m)) n := by
  intro i k
  apply Classical.byContradiction
  intro r
  have h := v i k 0
  rw [guard_full s r,stretch_zero,pow,stretch_zero] at h
  exact nlt (ll (Radius.pow_mono (leQ _ _)) h) b

end RR.Internal.Cubical
