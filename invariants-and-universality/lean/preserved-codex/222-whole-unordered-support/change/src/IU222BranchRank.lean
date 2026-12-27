import IU222FibreOrder
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y Z W : Real M → Real M}
    {T U : N M → Real M → Prop} {i j w a b c d : N M} {r : Real M}

theorem pred_plus (a : N M) : a ≤ S (pred a) := by
  rcases casesN a with e|⟨i,e⟩
  · rw [e]; exact zle _
  rw [e,pred_s]; exact refl _

theorem fibre_rank (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (u : ChoiceDef M U) (h : FibreOrder P X Y T U r)
    (g : P r) (i j w b : N M)
    (e : ∀ s, History P X (Cyl (X r) w) s → Y s = Y r → T i s → U j s) :
    rankAt P X Y T i b w r ≤ plus (lowerRank P X Y U j b w r) (S 1) := by
  let q := rankAt P X Y U j b w r
  have l : rankAt P X Y T i b w r ≤ S q := by
    refine (total _ _).resolve_right fun a => ?_
    have v := not_not.mp ((rank_spec p x y t i b w r).1.2 (S q) a)
    exact h i j _ (S q) b q ⟨⟨g,own _ _⟩,next q,v,(rank_spec p x y u j b w r).1.1,e⟩
  apply ll l
  have v := monoL (S 0) (pred_plus q)
  rw [ps,p0,ps,p0] at v
  rw [ps,show (1:N M) = S 0 from rfl,ps,p0]
  exact v

def cutIndex (F : N M → N M → Prop) (b : N M) := minim (fun a => ¬ F a b)

def IsGrid (F : N M → N M → Prop) (b : N M) :=
  Smallest (fun a => ¬ F a b) (cutIndex F b) ∧ cutIndex F b ≤ b

theorem reading_grid (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (i w b : N M) (r : Real M) : IsGrid (Reading P X Y T i w r) b := by
  let F := Reading P X Y T i w r
  have h : ¬ F b b := by
    rintro ⟨c,d,m,e,u⟩
    let C := Cell P X Y w (Cyl (Y r) m)
    have g : Region M C := fun r => cellDef p x y (Num.const _) (Num.const _) r
    have a := ratio_unit (P:=fun r => C r ∧ T i r) (Q:=C)
      (fun r => (g r).and (t (Num.const _) r)) g (fun _ => And.left) (u m (refl _))
    exact nlt (wt_monoR b (.inr a)) e
  have v := min_spec (P:=fun a => ¬ F a b)
    (fun a => (aboveD p x y t (Num.const _) (Num.const _) a (Num.const _) (RV.const _)).neg)
    ⟨b,h⟩
  exact ⟨v,(total _ _).resolve_right fun l => v.2 b l h⟩

theorem grid_half (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (l : 0 < b) (h : Reading P X Y T i w r 1 (S 1)) :
    b ≤ twice (cutIndex (Reading P X Y T i w r) b) := by
  refine (total _ _).resolve_right fun e => (reading_grid p x y t i w b r).1.1
    (above_down h l ?_)
  rw [one_mul,wt_comm,wt_two]
  exact .inr e

end IU222FO.Decode
