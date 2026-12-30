import FirstJump.Internal.Estimates.Scheme

/-! Formulas for matching and quantification over arbitrary model-coded
selectors. No bound on the table code is imposed. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open FirstJump.Scalar.Internal

structure SelectorV (A : Ctx M Γ) (Q : Γ → Selector M) : Prop where
  k : Num A (fun z => (Q z).k)
  l : Num A (fun z => (Q z).l)
  table : Num A (fun z => (Q z).table)

variable {Q : Γ → Selector M} {X Y : Γ → Real M}

theorem SelectorV.up (s : SelectorV A Q) :
    SelectorV A.up (fun z => Q z.1) := ⟨s.k.up,s.l.up,s.table.up⟩

theorem SelectorV.read (s : SelectorV A Q) (x : RV A X) :
    Num A (fun z => (Q z).read (X z)) :=
  s.table.look (cylD x s.l)

theorem SelectorV.miss (s : SelectorV A Q) (x : RV A X) (y : RV A Y) :
    D A (fun z => (Q z).Miss (action (Y z)) (X z)) :=
  (levelD s.k (s.read x)).and (((s.read x).eq (cylD (transformD M x y) s.k)).neg)

theorem SelectorV.matches (s : SelectorV A Q) (y : RV A Y) :
    D A (fun z => (Q z).Matches (action (Y z))) := by
  unfold Selector.Matches NullSet Thin
  apply D.allN
  apply D.exR
  let v := RV.view (V.last A.up)
  let n := Num.norm (V.last A)
  apply D.and (boundD v n.up)
  apply D.allR
  let x := RV.view (V.last A.up.up)
  exact (s.up.up.up.miss x y.up.up.up).imp (openD v.up n.up.up x)

theorem all_selectors {P : Γ → Selector M → Prop}
    (h : D A.up.up.up (fun z => P z.1.1.1
      ⟨asN M z.1.1.2,asN M z.1.2,asN M z.2⟩)) :
    D A (fun z => ∀ q, P z q) := by
  let U := fun z => ∀ a b t, P z ⟨a,b,t⟩
  have v : D A U := by
    apply D.allN
    apply D.allN
    apply D.allN
    exact h
  exact v.congr (fun _ => ⟨fun f q => f q.k q.l q.table,fun f _ _ _ => f _⟩)

theorem all_matching {P : Γ → Selector M → Prop} (y : RV A Y)
    (h : D A.up.up.up (fun z => P z.1.1.1
      ⟨asN M z.1.1.2,asN M z.1.2,asN M z.2⟩)) :
    D A (fun z => ∀ q, q.Matches (action (Y z)) → P z q) := by
  have v : SelectorV A.up.up.up (fun z => ⟨asN M z.1.1.2,asN M z.1.2,asN M z.2⟩) :=
    ⟨(Num.norm (V.last A)).up.up,(Num.norm (V.last A.up)).up,Num.norm (V.last A.up.up)⟩
  apply all_selectors
  exact (v.matches y.up.up.up).imp h

end FirstJump.Internal.Estimates
