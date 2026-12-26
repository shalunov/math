import IU622Horizontal
open IU16410 IU823FO Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622F
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

def inverse (M : Model.{u}) (f : M.obj) (j : N M) :=
  pick M.empty fun y => M.atPair f y j.v

theorem inv_v (f : M.obj) (x : Num A i) : V A (fun s => inverse M f (i s)) := by
  unfold inverse
  apply V.pick (r:=fun s y => M.atPair f y (i s).v)
  · fo
  · unfold Sets.atPair; fo

theorem inv_spec {B f y : M.obj} (hf : (native M).Map f B M.omega)
    (inj : (native M).InjOn f B) (hy : M.mem y B) :
    ∃ j : N M, inverse M f j = y := by
  let j : N M := ⟨read M f y,(hf.2 _ hy).1⟩
  refine ⟨j,?_⟩
  apply pick_spec (p:=fun z => M.atPair f z j.v) (hf.2 _ hy).2
  intro z hz
  have g := IU622.value (zf M) hf hz
  exact inj z y g.1 hy g.2.symm

def toggle (n : N M) : N M := if n = 0 then 1 else 0
theorem different (n : N M) : bool (toggle n) ≠ n := by
  unfold toggle
  by_cases h : n = 0
  · rw [ite_eq_left h,b1,h]; exact nz
  · rw [ite_eq_right h,b0]; exact Ne.symm h

def dodge (f : M.obj) (j w : N M) := snoc w (toggle (val M (inverse M f j) (lo w)))

def hitBox (a : Real M) (m v j u : N M) :=
  refineBox a m j (bundle m (horiz a m v (cp j u)) u)

def verticalStep (a : Real M) (m v : N M) (f : M.obj) (j w : N M) :=
  look (hitBox a m v j (dodge f j w)) m

def vertical (a : Real M) (m v : N M) (f : M.obj) :=
  iter (look v m) (verticalStep a m v f)

theorem step_vertical (a : Real M) (m v : N M) (f : M.obj) : Step (verticalStep a m v f) := by
  intro Γ A i j hi hj
  have e : Num A (fun s => dodge f (i s) (j s)) := by
    unfold dodge toggle
    apply numSnoc hj
    apply Num.cond
    · exact (Num.val (inv_v f hi) hj.lo).eq (Num.const _)
    · fo
    · fo
  exact Num.look (box_num a m hi (bundle_num m (horiz_num a m v (hi.cp e)) e)) (Num.const m)

theorem vertical_s {a : Real M} {m : N M} (d : DenseAt m a)
    (v : N M) (f : M.obj) (j : N M) :
    Pre (dodge f j (vertical a m v f j)) (vertical a m v f (S j)) := by
  let u := dodge f j (vertical a m v f j)
  have e := (box_spec d j (bundle m (horiz a m v (cp j u)) u)).2 m (next m)
  rw [bundle_right] at e
  unfold vertical
  rw [iter_succ _ (step_vertical a m v f)]
  exact e

theorem vertical_chain {a : Real M} {m : N M} (d : DenseAt m a)
    (v : N M) (f : M.obj) : Chain (vertical a m v f) := by
  constructor
  · apply graph_exists
    unfold vertical
    apply Num.iter (Num.const _) (by fo)
    apply step_vertical <;> fo
  · intro n
    have p := (vertical_s d v f n).1
    unfold dodge at p
    rw [(snoc_spec _ _).2.1] at p
    exact Sle.mp p
  · exact fun n => (snoc_spec _ _).1.trans (vertical_s d v f n)

theorem vertical_witness {a : Real M} {m : N M} (d : DenseAt m a)
    {C B : M.obj} (hc : CantorDomain M C) (small : (native M).AtMost B M.omega)
    (v : N M) : ∃ y, M.mem y C ∧ ¬M.mem y B ∧ Fits M y (look v m) ∧
      ∀ j, ∃ u, Fits M y (look (hitBox a m v j u) m) := by
  obtain ⟨f,hf,inj⟩ := small
  let V := vertical a m v f
  have c : Chain V := vertical_chain d v f
  have ins : Inside (lim V) := by
    obtain ⟨_,e⟩ := c.internal.repr
    rw [e]; apply graph_exists; unfold lim; fw
  let y := cantor (tape (lim V))
  have fit : ∀ j, Fits M y (V j) := by
    intro j i hi
    unfold y
    rw [(cantor_graph _).fun_eq,ins.bit_tape,c.readout hi]
  refine ⟨y,(hc _).mpr (cantor_ok _),?_,?_,?_⟩
  · intro hy
    obtain ⟨j,e⟩ := inv_spec hf inj hy
    have p : Fits M y (dodge f j (V j)) := fits_pre (fit (S j)) (vertical_s d v f j)
    unfold dodge at p
    rw [e] at p
    let n := val M y (lo (V j))
    have k := snoc_spec (V j) (toggle n)
    have b := p (lo (V j)) (by rw [k.2.1]; exact next _)
    change n = bool (look (snoc (V j) (toggle n)) (lo (V j))) at b
    rw [k.2.2] at b
    exact different n b.symm
  · have w := fit 0
    unfold V vertical at w
    rwa [iter_zero _ (step_vertical a m v f)] at w
  · intro j
    have w := fit (S j)
    unfold V vertical at w
    rw [iter_succ _ (step_vertical a m v f)] at w
    exact ⟨dodge f j (V j),w⟩

/-- Native finite-product Kuratowski–Ulam obstruction. Inside a relatively
comeager basic cylinder the last sections cannot all be countable.
The horizontal construction handles *all* vertical prefixes, including the
empty one. The vertical construction then diagonalizes against its actual
section, without any uniform enumeration of the sections. -/
theorem large_not_countable {C : M.obj} (hc : CantorDomain M C)
    {m : N M} {R : M.obj → M.obj → Prop}
    (h : LargeBox M C m R)
    (small : ∀ x, (native M).Map x m.v C → ∃ B, (native M).AtMost B M.omega ∧
      ∀ y, R x y → M.mem y B) : False := by
  obtain ⟨v,a,d,force⟩ := h
  obtain ⟨x,hx,init,horizfit⟩ := horizontal d hc v
  obtain ⟨B,hB,incl⟩ := small x hx
  obtain ⟨y,hy,skip,right,vert⟩ := vertical_witness d hc hB v
  apply skip
  apply incl y
  apply force x y ⟨hx,hy⟩ ⟨init,right⟩
  intro j
  obtain ⟨u,g⟩ := vert j
  exact ⟨hitBox a m v j u,(box_spec d j _).1,horizfit j u,g⟩

theorem countable_KU (ad : AD M) {C : M.obj} (hc : CantorDomain M C) :
    CountableKU M C := by
  intro m G z count
  rcases category_case ad hc G z m with h|h
  · exact h
  · apply False.elim
    apply large_not_countable hc h
    intro x hx
    obtain ⟨B,p,q⟩ := count x hx
    exact ⟨B,p,fun y => (q y).mpr⟩

/-- The only category dependency left here is the well-ordered union
theorem on this same model and its finite product charts. -/
theorem common_omission {u : IU622.Mode} (L : IU622.Data (native M) u)
    (ad : AD M) (ord : OrderedUnions M L.C) :
    ∃ P K S' T, Omission L P K S' T := by
  obtain ⟨W,hW⟩ := four_unions L ad ord (countable_KU ad L.cantor)
  exact omission_of_code L hW

end IU622F
