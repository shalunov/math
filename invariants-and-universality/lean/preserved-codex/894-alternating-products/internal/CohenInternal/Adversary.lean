import CohenInternal.SuffixCount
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

/-- Failure now forces a single fixed choice of indices and a cylinder
tuple defeating every internally coded finite series. The offending
earlier tuple can depend on the series. -/
theorem category_adversary (ad : AD M) (den : Density M) (f : ¬CatFull A W n) :
    ∃ e p r d j w, TableRow p ∧ CatForward A n e p r ∧
      ∀ L : Series M, ∃ T, Typical (look w n) (CatEscape A n e r d j T) ∧
        ¬Beats L j w n (CatTicketMiss r (bank A T n n) n w) := by
  obtain ⟨U,l,e,p,r,d,v,z,_,j,w,a,t⟩ := constrained_category ad den f
  obtain ⟨s,g,b⟩ := compile_gates U (S n) r
  refine ⟨e,p,r,d,j,w,v,z,fun L => ?_⟩
  obtain ⟨T,y,h⟩ := blocked_series ad a l (.inr (next n)) t L g b
  exact ⟨T,y,fun q => h ((suffix_cat l g b).mp q)⟩

theorem mixed_adversary (ad : AD M) (den : Density M) (f : ¬MixFull A W n) :
    ∃ e p r d j w, ReverseTable (indexed (hi (hi (hi e)))) p ∧ MixForward A n e p r ∧
      ∀ L : Series M, ∃ T, Typical (look w n)
        (fun g => Relative99 (MixEscape A n e r d j T g) (look w (S n))) ∧
        ¬Beats L j w n (MixTicketMiss r (bank A T n n) n w) := by
  obtain ⟨U,l,e,p,r,d,v,z,_,j,w,a,t⟩ := constrained_mixed ad den f
  obtain ⟨s,g,b⟩ := compile_gates U (S (S n)) r
  refine ⟨e,p,r,d,j,w,v,z,fun L => ?_⟩
  obtain ⟨T,y,h⟩ := blocked_series ad a l (.inr (IU823FO.trans (next n) (next _))) t L g b
  exact ⟨T,y,fun q => h ((suffix_mix l g b).mp q)⟩

theorem cat_ticket_pred (p : Op M) (B : Real M) (n w : N M) (f : Inside a) :
    LocalPred M (fun i => CatTicketMiss p B n w (a i)) := by
  intro Γ C I i
  have t := (projectC p ident (kon (look w n))).definition ((FnV.fixed f).call i)
    (RV.const (graph B))
  simp only [acceptedC_iff] at t
  exact t.neg

theorem mix_ticket_pred (p : Op M) (B : Real M) (n w : N M) (f : Inside a) :
    LocalPred M (fun i => MixTicketMiss p B n w (a i)) := by
  intro Γ C I i
  apply D.neg;apply D.exR
  let G := RV.view (V.last C)
  apply D.and (inCylD G (Num.const _))
  have t := (projectL p ident (kon (look w (S n)))).definition
    ((FnV.fixed f).call i.up) (Listing.graphD ((RV.const B).join G))
  simp only [acceptedL_iff] at t
  exact t

end CohenWords.Internal
