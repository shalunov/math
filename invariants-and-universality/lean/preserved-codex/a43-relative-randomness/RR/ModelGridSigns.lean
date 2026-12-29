import RR.ModelGridProject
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

open Representation Joint
variable {B R T U X Y : Real M} {p₁ q₁ : Op M}

theorem cut_scaled (a b k : N M) :
    IU823FO.cut (stretch a k) (stretch b k) = stretch (IU823FO.cut a b) k := by
  rcases total a b with h|h
  · rw [(cut_le _ _).mpr h,(cut_le _ _).mpr (stretch_mono k h),zero_stretch]
  obtain ⟨z,e⟩ := apart (.inr h)
  rw [e,stretch_add,Exit.cut_plus,Exit.cut_plus]

theorem term_old (p : LocalPred M P) (u : ∀ w, P w → Level h w) (a : N M)
    (l : k₀ < h) : term (inflate P h a) k₀ = stretch (term P k₀) (ev a) := by
  have e (b : N M) : count (signed (inflate P h a) k₀ b) =
      stretch (count (signed P k₀ b)) a := by
    have t : signed (inflate P h a) k₀ b = inflate (signed P k₀ b) h a := by
      funext z
      have x := (agreeCyl (sample_mem (Cyl (sample z) h))) _ l
      simp only [inflate,signed,pref,x.symm,and_assoc]
    rw [t]
    have y : LocalPred M (signed P k₀ b) := signedD p k₀ b
    exact (inflate_card y (finite_level y (fun z q => u _ q.1)) (fun z q => u _ q.1) a).value
  rw [term,e,e,distance,cut_scaled,cut_scaled,← stretch_add,square_scale]
  rfl

open Listing.Lottery.Shift.Energy (flip flip_bit flipD other unit_ne alternatives) in
theorem term_fresh (p : LocalPred M P) (l : h ≤ k₀) (d : k₀ < plus h a) :
    term (inflate P h a) k₀ = 0 := by
  let n := plus h a
  let f := fun z => Cyl (flip k₀ (sample z)) n
  have u : Inside f := graph_exists (cylD (flipD k₀ (sampleD (Num.norm (V.root M)))) (Num.const n))
  have r (z i : N M) (y : i < n) :
      bit (sample (f z)) i = if i = k₀ then other (bit (sample z) i) else bit (sample z) i :=
    ((agreeCyl (sample_mem (Cyl (flip k₀ (sample z)) n))) _ y).symm.trans (flip_bit _ _ _)
  have q (z) (c : inflate P h a z) : inflate P h a (f z) := by
    have g : Agree (sample (f z)) (sample z) h := by
      intro i b
      rw [r _ _ (tll b (leP _ _)),ite_eq_right (ne_of_lt (tll b l))]
    exact ⟨⟨_,rfl⟩,by rw [pref,cyl_eq g];exact c.2⟩
  have back (z) (c : inflate P h a z) : f (f z) = z := by
    apply equal_words (q _ (q _ c)).1 c.1
    intro i b
    rw [r _ _ b,r _ _ b]
    by_cases j : i = k₀
    · subst i
      rcases alternatives (sample z) k₀ with t|t <;>
        simp only [t,other,ite_true,ite_eq_right unit_ne]
    rw [ite_eq_right j,ite_eq_right j]
  have c (b : N M) := finite_level (signedD (inflateD p h a) k₀ b)
    (n:=n) (fun _ z => z.1.1)
  have w : count (signed (inflate P h a) k₀ 1) = count (signed (inflate P h a) k₀ 0) := by
    apply Card.value
    apply (c 0).map u
    · intro z w x y e
      exact (back z x.1).symm.trans ((congrArg f e).trans (back w y.1))
    intro z
    constructor
    · rintro ⟨x,y⟩
      exact ⟨f z,⟨q z x,by simp only [r _ _ d,ite_true,y,other,ite_eq_right unit_ne]⟩,back z x⟩
    rintro ⟨z,⟨x,y⟩,rfl⟩
    exact ⟨q z x,by simp only [r _ _ d,ite_true,y,other]⟩
  rw [term,w,distance,(cut_le _ _).mpr (refl _),p0,square,times_zero]

end RR.Internal.Cubical
