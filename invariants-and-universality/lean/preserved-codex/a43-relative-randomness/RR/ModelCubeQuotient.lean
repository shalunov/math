import RR.ModelCubeCut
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

def down (k x : N M) :=
  minim (fun r => stretch r k ≤ x ∧ ¬stretch (S r) k ≤ x)

theorem downD (v : Num A i) (w : Num A j) :
    Num A (fun z => down (i z) (j z)) := by
  have t := Num.norm (V.last A)
  exact minD (P:=fun z r => stretch r (i z) ≤ j z ∧ ¬stretch (S r) (i z) ≤ j z)
    (((stretchD t v.up).le w.up).and ((stretchD t.s v.up).le w.up).neg)

theorem down_spec (k x : N M) : stretch (down k x) k ≤ x ∧ x < stretch (S (down k x)) k := by
  let P := fun r => stretch r k ≤ x
  have v : LocalPred M P := fun r => (stretchD r (Num.const _)).le (Num.const _)
  obtain ⟨b,u,w⟩ := max_index v (by unfold P;rw [zero_stretch];exact zle _)
    ⟨S x,fun _ t => ltS.mpr (ll (Radius.grows _ _) t)⟩
  have s := (min_spec (P:=fun r => P r ∧ ¬P (S r))
    (fun t => (v t).and (v t.s).neg) ⟨b,u,w⟩).1
  exact ⟨s.1,(total _ _).resolve_left s.2⟩

theorem down_le (v : x < stretch (S m) n) : down n x ≤ m :=
  (total _ _).resolve_right (fun t => nlt (ll (stretch_mono n (Sle.mpr t))
    (down_spec n x).1) v)

theorem down_mono (v : x ≤ y) (k : N M) : down k x ≤ down k y :=
  down_le (llt v (down_spec k y).2)

theorem up_unit (x k : N M) : stretch (S x) k = plus (stretch x k) (pow k) := by
  rw [show S x = plus x 1 by rw [show (1:N M) = S 0 from rfl,ps,p0],stretch_add];rfl

theorem round_cap (u : x ≤ stretch m n) (v : t < pow n) : down n (plus x t) ≤ m := by
  apply down_le
  rw [up_unit]
  exact llt (monoL t u) (strictR _ v)

def Jump (k x t : N M) := S (plus x t) = stretch (S (down k x)) k

theorem jumpD (k : N M) : SeqDef M (Jump k) :=
  fun x t => (x.add t).s.eq (stretchD (downD (Num.const _) x).s (Num.const _))

theorem single_jump (x k : N M) :
    tally (Jump k x) (pow k) ≤ 1 := by
  have j : LocalPred M (Jump k x) := fun a => jumpD _ (Num.const _) a
  by_cases e : ∃ t, Jump k x t ∧ t < pow k
  · obtain ⟨t,u,v⟩ := e
    exact .inl (Card.eq (tally_card j _) (Card.one (a:=t) (fun i =>
      ⟨fun g => cancel (injS (g.1.trans u.symm)),by rintro rfl;exact ⟨u,v⟩⟩)))
  rw [Card.eq (tally_card j _) (Card.zero (fun i h => e ⟨i,h⟩))]
  exact zle _

theorem no_jump (u : t < pow n) (v : ¬Jump n x t) :
    down n (plus (S x) t) = down n (plus x t) := by
  rw [sp]
  apply anti _ (down_mono (.inr (next _)) _)
  apply down_le
  rcases total (S (plus x t)) (stretch (S (down n x)) n) with h|h
  · exact tll (h.resolve_left v) ((stretch_mono n
      (Sle.mpr (ltS.mpr (down_mono (leP _ _) n)))))
  have e := down_spec n x
  have c : S (plus x t) < stretch (S (S (down n x))) n := by
    rw [up_unit,← sp]
    exact llt (monoL _ (Sle.mpr e.2)) (strictR _ u)
  have a : S (down n x) ≤ down n (plus x t) :=
    (total _ _).resolve_right (fun r => nlt (ll (stretch_mono n (Sle.mpr r))
      (ltS.mp h)) (down_spec n _).2)
  exact tll c (stretch_mono _ (Sle.mpr (ltS.mpr a)))

end RR.Internal.Cubical
