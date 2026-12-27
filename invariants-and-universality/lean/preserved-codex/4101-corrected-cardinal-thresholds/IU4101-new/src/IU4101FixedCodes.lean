import IU4101CutAgreement
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]
universe v
variable {U : Type v} [Membership U U] {i : U → V}

/-- Recompile a fixed outer circuit inside the smaller model. The
internal target chart, the two countable admissibility tables and the
inner graph are constructed here. There are no hypotheses about
agreement of raw equivalences, output equivalences or basic tests. -/
theorem recompile (H : ZF V) (h : ZF U) (e : Initial i)
    {w a L W P C E Q A G K M X B R b c D Z J z o I H₀ S l u v t edges labels outputs : U}
    {C' E' Q' G' K' M' X' B' R' D' Z' F₁ f T' g : V}
    (ha : ord a) (ha' : ord (i a)) (ba : le b a) (cb : c ∈ b)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (tw' : tower (i w) (i a) (i L) C' E' Q') (lad' : ladder (i w) (i a) (i L))
    (dom : ∀ j, le j a → lim j → ∀ k, LadderDomain L j k ↔ k ∈ w)
    (left : Computed w a L W P C E A G K M X B R)
    (right : Computed (i w) (i a) (i L) (i W) (i P) C' E' (i A) G' K' M' X' B' R')
    (tags : TagTrace i G K M G' K' M')
    (lo : RawOpen w a X Z D J z o I)
    (ro : RawOpen (i w) (i a) X' Z' D' (i J) (i z) (i o) (i I))
    (co : HasCoords w X Z H₀ S l u v t)
    (co' : HasCoords (i w) X' Z' (i H₀) (i S) (i l) (i u) (i v) (i t))
    (bank : Bank (i w) (i a) (i J) (i z) (i o) (i L) C' F₁)
    (vf : val F₁ (i c) f) (sh : Shows (i w) (i J) (i z) (i o) f T')
    {Y' : V} (car : ∀ y, y ∈ Y' ↔ row C' (i c) y) (basic : Basic (i w) Y' T')
    (ma : Matrix w edges) (ml : Matrix w labels) (mm : Matrix w outputs)
    (wf : Founded (i w) (i edges)) (red : Reduction (i w) X' D' R' (i b) C' E' (i c) T' g)
    (on : OnCode (i w) D' T' g (i edges) (i labels) (i outputs)) :
    ∃ F₀ f₀ Y T d, Bank w a J z o L C F₀ ∧ val F₀ c f₀ ∧ Shows w J z o f₀ T ∧
      (∀ y, y ∈ Y ↔ row C c y) ∧ Basic w Y T ∧
      Reduction w X D R b C E c T d ∧ OnCode w D T d edges labels outputs ∧
      (∀ x y, val d x y → val g (i x) (i y)) ∧
      ¬ Defect w X D R b C E c T edges labels outputs := by
  have ca := subOfLe ha ba _ cb
  have pa : ¬ void a := fun no => no _ ca
  have pa' : ¬ void (i a) := mt (e.voidAbs a).mp pa
  have base (x : U) := zeroCode (x := x) tw (.inl (emptyBelow h lo.grid.zero ha pa)) lo.grid.zero
  have base' (x : V) := zeroCode (x := x) tw' (.inl (emptyBelow H ro.grid.zero ha' pa')) ro.grid.zero
  obtain ⟨F₀,p⟩ := bankExists h ha pa lo.grid lad tw dom
  obtain ⟨f₀,v₀⟩ := total p.1 ca
  obtain ⟨Y,cY⟩ := rowSet tw.1 (.inl ca)
  obtain ⟨T,bt,s⟩ := testsExist h lo.grid (bankIso p v₀) cY base
  obtain ⟨N,K₀,tables⟩ := tablesExist h lo.grid
  have inner := actualDictionary h lo.grid (bankIso p v₀) base tables s
  have outer := actualDictionary H ro.grid (bankIso bank vf) base' (tablesUp e tables) sh
  have rowfit := towerAbsolute H h e tw tw' lad' ha' (.inl ca)
  have up := bankUp H h e ha' tw tw' lad' p bank ca
  have agree : Agreement i w X D R b C E c T X' D' R' C' E' T' :=
    ⟨fun x hx => (ro.data _).mpr (dataUp e ((lo.data x).mp hx)),rowfit.1,
      basisAbs H h e lo ro co co',
      showsAbs e lo.grid ro.grid up v₀ vf (bankIso p v₀) (bankIso bank vf) s sh,
      cutAbs H h e ha ha' tw tw' lad' left right tags ba,rowfit.2⟩
  obtain ⟨d,r,do',tracks⟩ := reflectReduction H h e agree ma ml mm tables.left wf inner outer
    car basic red.1 on red.2.2
  exact ⟨F₀,f₀,Y,T,d,p,v₀,s,cY,bt,r,do',tracks,noDefect h ma ml (e.foundedDown wf) cY bt r do'⟩
end IU4101.Charts
