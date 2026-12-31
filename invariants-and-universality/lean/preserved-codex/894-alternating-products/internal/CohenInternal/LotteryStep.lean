import CohenInternal.Series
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

theorem loses_pred (L₀ : Series M) (j w k c : N M) (B : Real M) :
    LocalPred M (Loses L₀ j w k c B) :=
  fun i => losesD _ _ _ (Num.const _) (Num.const _) (RV.const _) i

theorem gate_rare (p : Gate W i a₁ c₀) (y : bit W i = 1)
    (r : Relative99 P₁ (look u i)) (s : Thin Q₁ (S (S (S (lo (look u i))))))
    (g : ∀ R, P₁ R → ¬Q₁ R → Rare (L₀.tickets k) (plus (three M) b₀)
      (Loses L₀ j u k c₀ (join B R))) :
    Rare (L₀.tickets k) b₀ (Loses L₀ j u k a₁ B) := by
  have f (R) (h : P₁ R) (q : ¬Q₁ R) : Rare (L₀.tickets k) (plus (three M) b₀)
      (fun t => ¬Hits (indexed c₀) (graph (join B R)) (L₀.args j u k t)) := by
    have v := g R h q
    unfold Loses at v
    simpa only [OpenCode,run_spec] using v
  have v := fair_tickets (L₀.args_in j u k) (indexed c₀) B (L₀.tickets k) b₀ r s f
  apply v.sub (fail_majorityD _ _ (L₀.args_in j u k) _) (loses_pred _ _ _ _ _ _)
  intro t _ q h
  apply q
  apply ((p.measure y _ _)).mpr
  simp only [Series.args,hi_cp,OpenCode,run_spec]
  exact h

theorem gate_fair (ad : AD M) (p : Gate W i a₁ c₀) (y : bit W i = 1)
    (d : Region M P₁) (r : Relative99 P₁ (look u i))
    (h : ∀ R, P₁ R → Later L₀ j u c₀ (plus (three M) b₀) (join B R)) :
    Later L₀ j u a₁ b₀ B := by
  let F := fun t R => P₁ R → ∀ k, t ≤ k →
    Rare (L₀.tickets k) (plus (three M) b₀) (Loses L₀ j u k c₀ (join B R))
  have df : ChoiceDef M F := by
    intro Γ C I X t x
    apply D.imp (d x);apply D.allN
    let k := Num.norm (V.last C)
    apply D.imp (t.up.le k)
    apply rareD (Q:=fun z => Loses L₀ j u (asN M z.2) c₀ (join B (X z.1)))
      ((FnV.fixed L₀.ticketsIn).call k) (Num.const _)
    exact losesD _ _ _ k.up (Num.const _) ((RV.const _).join x.up.up) (Num.norm (V.last _))
  have g : nested F := fun l R t a k v => t a k (ll l v)
  have a (R) : ∃ t, F t R := by
    by_cases e : P₁ R
    · obtain ⟨t,v⟩ := h R e
      exact ⟨t,fun _ => v⟩
    exact ⟨0,fun u => (e u).elim⟩
  obtain ⟨m,v⟩ := eventual_all ad df g a (S (S (S (lo (look u i)))))
  exact ⟨m,fun k l => gate_rare p y r v fun _ e q => (not_not.mp q) e k l⟩

theorem gate_later (ad : AD M) (p : Gate W i a₁ c₀)
    (d : Region M P₁) (r : HighDraw W i (look u i) P₁)
    (h : ∀ R, P₁ R → Later L₀ j u c₀ (plus (three M) b₀) (join B R)) :
    Later L₀ j u a₁ b₀ B := by
  by_cases y : bit W i = 1
  · exact gate_fair ad p y d (r.1 y) h
  obtain ⟨R,l,g⟩ := (r.2 y).witness
  obtain ⟨m,z⟩ := h R g
  refine ⟨m,fun k v => (z k v).relax.sub (loses_pred _ _ _ _ _ _) (loses_pred _ _ _ _ _ _) ?_⟩
  intro t _ q h
  apply q
  apply (p.category y _ _).mpr
  exact ⟨R,by rwa [Series.args,hi_cp],h⟩

end CohenWords.Internal
