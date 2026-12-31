import CohenInternal.RowGuard
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Reading Listing.Lottery Listing.Lottery.Shift

variable {F₀ : N M → N M → Prop} {r t h l b₀ : N M}

variable {D₀ D₁ : N M → Prop} {x y : Γ → Real M} {K₀ : Γ → N M}

open Representation (indexed)
variable {L₀ : Series M} {u c₀ a₁ : N M}

variable {g : Grid n w} {s₀ z l₀ : N M}

variable {v : N M}

def rate (t b : N M) := plus t (plus (S b) (S b))

theorem rate_eq (t b : N M) :
    plus t (plus (S b) (requests b (rate t b))) = plus (rate t b) (rate t b) := by
  rw [requests,←add_assoc (S b),←add_assoc]
  rfl

theorem rare_overcharge {g : Grid (fields k) (pow h)} {Y : Real M}
    (l : S (plus (S j) (S u)) ≤ k) (a : Level k v)
    (t₀ : ∀ s, RowsOf k (g.enumer s) (b s)) (q : LocalPred M D₀)
    (f : ∀ s, g.get s (cp v (Cyl Y k)) = 0 → D₀ s → ¬Affordable (b s) v j u)
    (r : h = rate (S (plus (S j) (S u))) b₀) :
    Rare (volume (pow h) (fields k)) (plus (S b₀) (requests b₀ h))
      (fun s => g.get s (cp v (Cyl Y k)) = 0 ∧ D₀ s) := by
  let w := Cyl Y 0
  let t := S (plus (S j) (S u))
  have z : lo w = 0 := lo_tab _ _
  apply clopen_markov (w:=w) (t:=t)
    (fun s => ((g.getD s (Num.const _)).eq (Num.const _)).and (q s))
    (otherD g k v (Cyl Y k)) (otherL _ _ _ _) _ (by rw [z];exact zle _)
  · rintro s _ ⟨y,d⟩ x
    rw [z,zp] at x
    exact f s y d (afford_other l a (t₀ s) y x)
  · intro R
    have e : plus t (plus (S b₀) (requests b₀ h)) = plus h h := by
      rw [r];exact rate_eq _ _
    rw [e]
    exact other_high a ⟨Y,rfl⟩ R
  intro _ R _
  exact (own Y 0).transfer (by rw [z];exact fun _ t => (lt0 _ t).elim)

theorem row_lottery {V Y : Real M}
    (l : S (plus (S j) (S u)) ≤ k) (q : LocalPred M D₀)
    (f : ∀ s, D₀ s →
      ¬(Affordable ((catSeries h).table (cp k s)) (Cyl V k) j u ∧
        Mask (look (hi ((catSeries h).table (cp k s))) (Cyl V k)) (Cyl Y k)))
    (r : h = rate (S (plus (S j) (S u))) b₀) :
    Rare ((catSeries h).tickets k) (plus (S b₀) (requests b₀ h))
      (fun s => (canon (fields k) (pow h)).get s (cp (Cyl V k) (Cyl Y k)) = 0 ∧ D₀ s) := by
  apply rare_overcharge (b:=fun s => (catSeries h).table (cp k s)) l
    (show Level k (Cyl V k) from ⟨V,rfl⟩) (catSeries_spec h k) q _ r
  intro s z d t
  apply f _ d
  exact ⟨t,((catSeries_spec h k s).2 _ ⟨V,rfl⟩ _).mpr ⟨⟨Y,rfl⟩,z⟩⟩

end CohenWords.Internal
