import YuRules

/-! Every side condition of the finite evaluator is checked by a program
on the original graph. Quantification over the mask is explicitly bounded. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}
namespace Finite
variable {X : Real M} {r s t e i₀ y₀ : N M}

open Computes
variable {o a b c d : Fn M} {P Q H : N M → Prop}

theorem selectPC (h : Check o P) (u : Check o Q) (v : Check o H) [DecidablePred P] :
    Check o (fun i => if P i then Q i else H i) :=
  (h.choose u v).cong fun i => by by_cases l : P i <;> simp only [l,ite_true,ite_false]
theorem impliesPC (h : Check o P) (u : Check o Q) :
    Check o (fun i => P i → Q i) :=
  (h.both u.neg).neg.congr fun _ => by simp

theorem rowPC (t : Computes o a) (e : Computes o b) (i : Computes o c) (y : Computes o d) :
    Check o (fun z => Row (a z) (b z) (c z) (d z)) := by
  have p := e.pair (i.pair y)
  exact (Check.lt p t.left).both (Check.eq (t.look p) (kon 0)).neg

theorem range_row (h : Row t e i₀ y₀) :
    e < lo t ∧ i₀ < lo t ∧ y₀ < lo t :=
  ⟨llt (cpL _ _) h.1,llt (ll (cpL _ _) (cpR _ _)) h.1,llt (ll (cpR _ _) (cpR _ _)) h.1⟩

theorem childPC {T : N M → N M → Prop} (t : Computes o a) (e : Computes o b)
    (i : Computes o c) (p : Check o (fun z => T (lo z) (hi z))) :
    Check o (fun z => ∃ v, Row (a z) (b z) (c z) v ∧ T z v) := by
  have q := rowPC (t.ap ident.left) (e.ap ident.left) (i.ap ident.left) ident.right
  apply (checkSome (T:=fun z v => Row (a z) (b z) (c z) v ∧ T z v) (q.both p) t.left).congr
  exact fun _ => ⟨fun ⟨v,_,h⟩ => ⟨v,h⟩,fun ⟨v,h⟩ => ⟨v,(range_row h.1).2.2,h⟩⟩

set_option maxHeartbeats 6500000 in
theorem rulePC (t : Computes (bit X) a) (e : Computes (bit X) b)
    (i : Computes (bit X) c) (y : Computes (bit X) d) :
    Check (bit X) (fun z => Rule X (a z) (b z) (c z) (d z)) := by
  have f := e.right.left
  have g := e.right.right.left
  have l := e.right.right.right
  have u := y.ap ident.left
  have v := t.ap ident.left
  have w := i.ap ident.left
  unfold Rule
  dsimp only
  apply selectPC (Check.eq e.left (kon 0))
  · exact Check.eq y ((Computes.self (bitIn X)).ap i)
  apply selectPC (Check.eq e.left.prev (kon 0))
  · exact Check.eq y i
  apply selectPC (Check.eq e.left.prev.prev (kon 0))
  · exact Check.eq y f
  apply selectPC (Check.eq e.left.prev.prev.prev (kon 0))
  · exact childPC (T:=fun z r => d z = S r) t f i (Check.eq u ident.right.succ)
  apply selectPC (Check.eq e.left.prev.prev.prev.prev (kon 0))
  · exact childPC (T:=fun z r => d z = lo r) t f i (Check.eq u ident.right.left)
  apply selectPC (Check.eq e.left.prev.prev.prev.prev.prev (kon 0))
  · exact childPC (T:=fun z r => d z = hi r) t f i (Check.eq u ident.right.right)
  apply selectPC (Check.eq e.left.prev.prev.prev.prev.prev.prev (kon 0))
  · apply childPC t g i
    exact rowPC v (f.ap ident.left) ident.right u
  apply selectPC (Check.eq e.left.prev.prev.prev.prev.prev.prev.prev (kon 0))
  · apply childPC t f i
    apply childPC v (g.ap ident.left) w
    exact Check.eq (u.ap ident.left) (ident.left.right.pair ident.right)
  apply selectPC (Check.eq e.left.prev.prev.prev.prev.prev.prev.prev.prev (kon 0))
  · apply selectPC (Check.eq i.right (kon 0)) (rowPC t f i.left y)
    apply childPC t e (i.left.pair i.right.prev)
    exact rowPC v (g.ap ident.left) (w.left.pair (w.right.prev.pair ident.right)) u
  apply selectPC (Check.eq e.left.prev.prev.prev.prev.prev.prev.prev.prev.prev (kon 0))
  · apply (rowPC t f (i.pair y) (kon 0)).both
    apply checkEvery _ y
    apply childPC v (f.ap ident.left) (w.pair ident.right)
    exact (Check.eq ident.right (kon 0)).neg
  apply childPC t f i
  exact selectPC (Check.eq ident.right (kon 0))
    (rowPC v (g.ap ident.left) w u) (rowPC v (l.ap ident.left) w u)

theorem verifiedPC (x : Real M) (t : Computes (bit x) a) :
    Check (bit x) (fun z => Verified x (a z)) := by
  apply Check.congr (P:=fun z => ∀ e, e < lo (a z) → ∀ i, i < lo (a z) →
    ∀ y, y < lo (a z) → Row (a z) e i y → Rule x (a z) e i y)
  · apply checkEvery _ t.left
    apply checkEvery _ (t.ap ident.left).left
    apply checkEvery _ (t.ap ident.left.left).left
    have v := t.ap ident.left.left.left
    exact impliesPC (rowPC v ident.left.left.right ident.left.right ident.right)
      (rulePC v ident.left.left.right ident.left.right ident.right)
  exact fun _ => ⟨fun h e i y p => h e (range_row p).1 i (range_row p).2.1 y
    (range_row p).2.2 p,fun h e _ i _ y _ => h e i y⟩

theorem verifiedD (x : Real M) (n : Num A i) :
    D A (fun z => Verified x (i z)) := (verifiedPC x ident).localPred n
theorem rowD {l : Γ → N M} (a : Num A i) (b : Num A j) (c : Num A k) (d : Num A l) :
    D A (fun z => Row (i z) (j z) (k z) (l z)) :=
  maskD a (b.cp (c.cp d))
theorem outD (x : Real M) (a : Num A i) (b : Num A j) (c : Num A k) :
    D A (fun z => Out x (i z) (j z) (k z)) := by
  apply D.exN
  let t := Num.norm (V.last A)
  exact (verifiedD x t).and (rowD t a.up b.up c.up)

end Finite
end IU8114
