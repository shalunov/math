import IUS73Obstruction
/-! Both nested almost-everywhere predicates in the residual test are
definable in the membership model, including its Borel and countability
clauses. -/
open IU16410 IU823FO IU881 IU821FO IU873 Classical
noncomputable section
namespace IU873Support
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x y z : Γ → Real M}
variable {I a H : M.obj} {b : Real M}

variable {f g : Γ → M.obj}

theorem atomlessD (v : V A f) (w : RV A x) :
    D A fun t => Atomless (f t) (x t) := by
  apply D.all
  apply fairD
  intro Δ B l y u h
  exact ((drawV (v.up.pull u) (w.up.pull u) h).eq ((V.last A).pull u)).neg

theorem classD (d : V A f) : D A fun t => countableClass (M:=M) (f t) := by
  apply D.ex
  apply D.and
  · unfold Maps;fo
  apply D.all
  let y := V.last A.up
  apply D.imp (y.mem d.up.up)
  apply D.exN
  exact ((V.last A).up.up.rd (Num.norm (V.last _)).v).eq y.up

theorem obstructionD (b : Real M) (v : V A f) (w : RV A x) :
    D A fun t => Obstruction (f t) b (x t) := by
  apply D.and
  · unfold Maps;fo
  apply D.and (atomlessD v w)
  apply D.and
  · apply IU881.allR
    apply fairD
    intro Δ B l t u h
    apply IU881.allR
    let y := RV.view (V.last B)
    let z := RV.view ((V.last A).pull u)
    let a₀ := drawV (v.up.pull u) (w.up.pull u) h
    exact ((V.degree y).eq a₀.up).imp (D.TLe y z.up).neg
  apply D.ex
  apply D.exR
  apply D.exR
  let G := (V.last A).up.up
  let C := (RV.view (V.last A.up)).up
  let E := RV.view (V.last A.up.up)
  apply D.and (borelD G C)
  apply D.and (smallD E)
  apply D.and
  · apply IU881.allR
    let t := RV.view (V.last A.up.up.up)
    apply D.imp (allOpenD E.up t).neg
    apply IU881.allR
    let y := RV.view (V.last A.up.up.up.up)
    apply D.imp (relD G.up.up t.up y)
    let c := w.up.up.up.up.up
    exact ((V.degree y).eq (drawV v.up.up.up.up.up c t.up)).and
      ((lowD (RV.const b) y).and ((D.TLe c y).neg.and (classD (V.degree y))))
  apply IU881.allR;apply IU881.allR;apply IU881.allR;apply IU881.allR
  let t := (RV.view (V.last A.up.up.up)).up.up.up
  let u := (RV.view (V.last A.up.up.up.up)).up.up
  let y := (RV.view (V.last A.up.up.up.up.up)).up
  let z := RV.view (V.last A.up.up.up.up.up.up)
  let c := w.up.up.up.up.up.up.up
  apply D.imp (allOpenD E.up.up.up.up t).neg
  apply D.imp (allOpenD E.up.up.up.up u).neg
  apply D.imp (relD G.up.up.up.up t y)
  apply D.imp (relD G.up.up.up.up u z)
  exact ((V.degree (joinV c t)).eq (V.degree (joinV c u))).imp ((V.degree y).eq (V.degree z))

theorem suspectsD (I a H : M.obj) (b : Real M) (n : Num A i) :
    D A fun t => suspects I a H b (i t) := by
  apply fairD
  intro Δ B l t u h
  apply fairD
  intro Θ P r s p w
  let j := (n.pull u).pull p
  exact obstructionD b (frozenV _ _ _ j (h.pull p))
    (joinV (RV.view ((V.const a).rd j)) w)
end IU873Support
