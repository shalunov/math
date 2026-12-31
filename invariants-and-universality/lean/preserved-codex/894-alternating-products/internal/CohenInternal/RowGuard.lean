import CohenInternal.RowsCode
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

theorem dyadic_le (l : i ≤ k) : pow i ≤ pow k := by
  obtain ⟨j,rfl⟩ := apart l
  apply D.ind (r:=fun j => pow i ≤ pow (plus i j)) _ _ _ j
  · exact (Num.const _).le (stretchD (Num.const _) ((Num.const _).add (Num.norm (V.root M))))
  · rw [p0];exact refl _
  intro j e
  rw [ps,pow,pow,stretch_s]
  exact ll e (leP _ _)

theorem thin_cyl (Y : Real M) (l : i ≤ k) : Thin (fun R => Cyl R k = Cyl Y k) i := by
  have c := block_card Y k 0
  rw [p0,pow,stretch_zero] at c
  have e : stretch (size (onBlock universeSet Y k) k) i ≤ pow k := by
    rw [size,c.value]
    exact dyadic_le l
  exact (clopen_thin (blockR (univR M) _ _) (blockL (univL _) _ (refl _)) e).sub
    fun _ t => ⟨equal_prefix t.symm (refl _),trivial⟩

def Other (g : Grid n w) (k v z s : N M) (R : Real M) :=
  g.get s (cp v z) = 0 ∧ Cyl R k ≠ z ∧ g.get s (cp v (Cyl R k)) = 0

theorem otherD (g : Grid n w) (k v z : N M) : ChoiceDef M (Other g k v z) := by
  intro Γ C I X i x
  let c := cylD x (Num.const k)
  exact ((g.getD i (Num.const _)).eq (Num.const _)).and
    ((c.eq (Num.const _)).neg.and ((g.getD i ((Num.const _).cp c)).eq (Num.const _)))

theorem otherL (g : Grid n w) (k v z i : N M) : Local k (Other g k v z i) := by
  intro x y a b
  unfold Other
  rw [← cyl_eq a]
  exact b

theorem afford_other {g : Grid (fields k) w} {Y : Real M}
    (l : S (plus (S j) (S u)) ≤ k) (a : Level k v)
    (t₀ : RowsOf k (g.enumer s₀) t) (y : g.get s₀ (cp v (Cyl Y k)) = 0)
    (d : Thin (Other g k v (Cyl Y k) s₀) (S (plus (S j) (S u)))) :
    Affordable t v j u := by
  obtain ⟨U,b,h⟩ := (thin_cyl Y l).either d
  have q := clopen_le (rowR t v) (rowL t v) b (by
    intro R r
    apply h
    by_cases c : Cyl R k = Cyl Y k
    · exact .inl c
    unfold rowEvent at r
    rw [t₀.1] at r
    exact .inr ⟨y,c,((t₀.2 v a _).mp r).2⟩)
  rwa [row_eq] at q

theorem other_high {g : Grid (fields k) (pow h)} (v₀ : Level k v) (z₀ : Level k z)
    (R : Real M) :
    Rare (volume (pow h) (fields k)) (plus h h) (fun s => Other g k v z s R) := by
  have d : LocalPred M (fun s => Other g k v z s R) := fun i => otherD _ _ _ _ i (RV.const R)
  by_cases q : Cyl R k = z
  · have e := (tally_card (P:=fun s => Other g k v z s R) d (volume (pow h) (fields k))).eq (Card.zero fun _ t => t.1.2.1 q)
    unfold Rare
    rw [e,zero_stretch]
    exact zle _
  exact two_selected (g:=g) (field_bound v₀ z₀) (field_bound v₀ (show Level k (Cyl R k) from ⟨R,rfl⟩))
    (fun v => q (cp_inj v).2.symm) d (fun _ _ t => ⟨t.1,t.2.2⟩)

end CohenWords.Internal
