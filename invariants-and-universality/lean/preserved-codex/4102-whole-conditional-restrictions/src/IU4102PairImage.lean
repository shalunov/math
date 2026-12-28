import IU4102OpenPair
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o e N X p u v V₀ V₁ V₂ V₃ D P : V}

private def EqualOutputs (w u v V₀ V₁ V₂ V₃ P : V) : Prop :=
  ∀ t, t ∈ P ↔ maps t w w ∧ ∃ s r Y Z, val u t s ∧ val v t r ∧
    val V₀ s Y ∧ val V₁ s Z ∧ val V₂ r Y ∧ val V₃ r Z

private theorem EqualOutputs.swap (eq : EqualOutputs w u v V₀ V₁ V₂ V₃ P) :
    EqualOutputs w v u V₂ V₃ V₀ V₁ P := by
  intro t
  rw [eq]
  apply and_congr_right
  intro _
  constructor <;> rintro ⟨s,r,Y,Z,ts,tr,sy,sz,ry,rz⟩ <;>
    exact ⟨r,s,Y,Z,tr,ts,ry,rz,sy,sz⟩

private theorem EqualOutputs.spread (prod : StreamProduct w u v)
    (one : OpenPair w I z o N X V₀ V₁) (two : OpenPair w I z o N X V₂ V₃)
    (incl : ∀ Y Z, (∃ s, val V₀ s Y ∧ val V₁ s Z) → ∃ r, val V₂ r Y ∧ val V₃ r Z)
    (eq : EqualOutputs w u v V₀ V₁ V₂ V₃ P) : Spread w u P := by
  intro t s d tp ts dw
  obtain ⟨_,s',r,Y,Z,ts',tr,sy,sz,ry,rz⟩ := (eq t).mp tp
  cases unique prod.fst ts' ts
  refine ⟨d,dw,?_⟩
  intro b gb word
  obtain ⟨Y',by'⟩ := total one.graphs.1 gb
  obtain ⟨Z',bz⟩ := total one.graphs.2 gb
  obtain ⟨c,cy,cz⟩ := incl Y' Z' ⟨b,by',bz⟩
  obtain ⟨ny,nz⟩ := one.keep _ _ _ _ _ _ _ sy sz by' bz dw word
  obtain ⟨h,gh,rh,hy,hz⟩ := two.reopen _ _ _ _ _ _ _ ry rz cy cz dw ny nz
  obtain ⟨t',tb,th⟩ := prod.pair b h gb gh
  exact ⟨t',(eq t').mpr ⟨(typed prod.fst tb).1,b,h,Y',Z',tb,th,by',bz,hy,hz⟩,
    tb,(prod.prefixEq _ _ _ _ _ _ _ ts tr tb th dw).mpr ⟨word,rh⟩⟩

private theorem EqualOutputs.closed (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (one : OpenPair w I z o N X V₀ V₁) (two : OpenPair w I z o N X V₂ V₃)
    (eq : EqualOutputs w u v V₀ V₁ V₂ V₃ P) : ClosedCodes w P := by
  have uniqueLimit {A B : V} (ax : A ∈ X) (bx : B ∈ X)
      (hit : ∀ d, d ∈ w → ∃ C, C ∈ X ∧ Near w I z o N d C A ∧ Near w I z o N d C B) :
      A = B := by
    have ra := (chart.space _).mp ax
    have rb := (chart.space _).mp bx
    apply graphValUnique H ra.family rb.family
    intro k f
    by_cases ka : k ∈ a
    · refine chart.equalAtLimit H hw num bank ka ax bx ?_ f
      intro d dw
      obtain ⟨C,cx,ca,cb⟩ := hit d dw
      exact ⟨C,C,cx,cx,ca,cb,fun _ => Iff.rfl⟩
    exact iff_of_false (fun af => ka (typed ra.family af).1) (fun bf => ka (typed rb.family bf).1)
  refine ⟨fun t tp => ((eq t).mp tp).1,?_⟩
  intro t gt approx
  obtain ⟨s,ts⟩ := total prod.fst gt
  obtain ⟨r,tr⟩ := total prod.snd gt
  obtain ⟨Y,sy⟩ := total one.graphs.1 (typed prod.fst ts).2
  obtain ⟨Z,sz⟩ := total one.graphs.2 (typed prod.fst ts).2
  obtain ⟨B,rb⟩ := total two.graphs.1 (typed prod.snd tr).2
  obtain ⟨C,rc⟩ := total two.graphs.2 (typed prod.snd tr).2
  have hit (d : V) (dw : d ∈ w) : ∃ A F, A ∈ X ∧ F ∈ X ∧
      Near w I z o N d A Y ∧ Near w I z o N d A B ∧
      Near w I z o N d F Z ∧ Near w I z o N d F C := by
    obtain ⟨t',tp,word⟩ := approx d dw
    obtain ⟨_,s',r',A,F,ts',tr',sa,sf,ra,rf⟩ := (eq t').mp tp
    obtain ⟨ss,rr⟩ := (prod.prefixEq _ _ _ _ _ _ _ ts' tr' ts tr dw).mp word
    obtain ⟨ay,fz⟩ := one.keep _ _ _ _ _ _ _ sa sf sy sz dw ss
    obtain ⟨ab,fc⟩ := two.keep _ _ _ _ _ _ _ ra rf rb rc dw rr
    exact ⟨A,F,(typed one.graphs.1 sa).2,(typed one.graphs.2 sf).2,ay,ab,fz,fc⟩
  have yb := uniqueLimit (typed one.graphs.1 sy).2 (typed two.graphs.1 rb).2 (by
    intro d dw
    obtain ⟨A,_,ax,_,ay,ab,_⟩ := hit d dw
    exact ⟨A,ax,ay,ab⟩)
  have zc := uniqueLimit (typed one.graphs.2 sz).2 (typed two.graphs.2 rc).2 (by
    intro d dw
    obtain ⟨_,F,_,fx,_,_,fz,fc⟩ := hit d dw
    exact ⟨F,fx,fz,fc⟩)
  exact (eq t).mpr ⟨gt,s,r,Y,Z,ts,tr,sy,sz,yb.symm ▸ rb,zc.symm ▸ rc⟩

/-- A residual set of parameters in the first presentation has exact
output matches passing the given tests in the second presentation. -/
theorem OpenPair.image (H : ZF V) (hw : omega w) (ad : AD w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (one : OpenPair w I z o N X V₀ V₁) (two : OpenPair w I z o N X V₂ V₃)
    (same : ∀ Y Z, (∃ s, val V₀ s Y ∧ val V₁ s Z) ↔ ∃ r, val V₂ r Y ∧ val V₃ r Z)
    (tests : RealTests w D) :
    ∃ A, RealTests w A ∧ ∀ s Y Z, val V₀ s Y → val V₁ s Z → Passes w A s →
      ∃ r, Passes w D r ∧ val V₂ r Y ∧ val V₃ r Z := by
  obtain ⟨S,gs⟩ := graphSpace H w w
  obtain ⟨P,ep⟩ := sep H S (fun t => ∃ s r Y Z, val u t s ∧ val v t r ∧
      val V₀ s Y ∧ val V₁ s Z ∧ val V₂ r Y ∧ val V₃ r Z)
    (ex (ex (ex (ex (both (valF 5 4 3) (both (valF 6 4 2) (both (valF 7 3 1)
      (both (valF 8 3 0) (both (valF 9 2 1) (valF 10 2 0))))))))))
    (push u (push v (push V₀ (push V₁ (push V₂ fun _ => V₃)))))
    (by intro; simp only [exS,andS,valS,push])
  have eq : EqualOutputs w u v V₀ V₁ V₂ V₃ P :=
    fun t => (ep t).trans (and_congr (gs t) Iff.rfl)
  have cover (s : V) (g : maps s w w) : ∃ t, t ∈ P ∧ val u t s := by
    obtain ⟨Y,sy⟩ := total one.graphs.1 g
    obtain ⟨Z,sz⟩ := total one.graphs.2 g
    obtain ⟨r,ry,rz⟩ := (same Y Z).mp ⟨s,sy,sz⟩
    obtain ⟨t,ts,tr⟩ := prod.pair s r g (typed two.graphs.1 ry).1
    exact ⟨t,(eq t).mpr ⟨(typed prod.fst ts).1,s,r,Y,Z,ts,tr,sy,sz,ry,rz⟩,ts⟩
  obtain ⟨A,ga,get⟩ := prod.spreadTests H hw ad (eq.closed H hw num bank chart prod one two)
    cover (eq.spread prod one two fun Y Z => (same Y Z).mp)
    (eq.swap.spread prod.swap two one fun Y Z => (same Y Z).mpr) tests
  refine ⟨A,ga,?_⟩
  intro s Y Z sy sz ok
  obtain ⟨t,r,tp,ts,tr,pr⟩ := get s (typed one.graphs.1 sy).1 ok
  obtain ⟨_,_,_,_,_,ts',tr',sy',sz',ry,rz⟩ := (eq t).mp tp
  cases unique prod.fst ts' ts
  cases unique prod.snd tr' tr
  exact ⟨r,pr,unique one.graphs.1 sy' sy ▸ ry,unique one.graphs.2 sz' sz ▸ rz⟩

#print axioms OpenPair.image

end IU4102.Native
