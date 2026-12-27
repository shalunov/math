import IU4101FusionLimit
import IU4101SecondPrefixRange
import IU4101RectangleGuard

open IU4101RectangleGuard
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101ClosedShapeCode
open IU4101MatchingCertificate IU4101TypedGuardTests IU4101SignedBasis IU4101FiniteBasis
open IU4101CoreRequestSequence IU4101ActualRankQueries IU4101NumericBorel IU4102.Native Classical
noncomputable section
namespace IU4101Fusion
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 13000

variable (e : Context M) {d x y : M.obj}

def decided (d : M.obj) (j : N M) := signBit (run e d (S (readAt j))) = 0

theorem decided_code {d : Γ → M.obj} {j : Γ → N M} (dd : V A d) (dj : Num A j) :
    D A (fun t => decided e (d t) (j t)) :=
  (run_code e dd (((Num.const (cp 0 1)).cp dj).s)).hi.hi.hi.hi.eq (Num.const 0)

theorem decided_presented {C : M.obj} (basis : Refined e.P C e.R)
    (obs : Presented e.R e.P.X (Seen e.P e.R e.B e.E)) :
    Presented e.R e.P.X (decided e) := by
  let input := fun q : N M => cp 0 (cp (S (readAt (lo q))) (hi q))
  have p := (run_presented e basis obs).pull (f:=input)
    (fun a => (Num.const 0).cp (((Num.const (cp 0 1)).cp a.lo).s.cp a.hi))
  have b := Presented.static e.P basis (B:=fun q => signBit (hi q) = 0)
    (fun a => a.hi.hi.hi.hi.hi.eq (Num.const 0))
  refine ((p.and b).exists_where (Rel:=fun j q => j = lo q)
    (fun j q => j.eq q.lo)).congr (fun z _ j => ?_)
  simp only [input,hi_cp,lo_cp]
  constructor
  · rintro ⟨q,rfl,h,s⟩
    exact show signBit (run e z (S (readAt (lo q)))) = 0 from h ▸ s
  · intro h
    exact ⟨cp j (run e z (S (readAt j))),by simp,by simp,by simpa [decided] using h⟩

/-- Every later completion, independently of its not-yet-assigned
slots, has the same answer at this original observation. -/
theorem stable_atom (loc : Local e) (hd : M.mem d e.P.X) (fx : IU4102.val e.F d x)
    (hx : M.mem x e.P.X) (trees : AddressTrees M.omega e.P.a e.L e.W)
    (j : N M) {m : N M} (later : S (readAt j) ≤ m) {V : M.obj}
    (act : TreeAction M.omega e.P.a e.L e.W V) (com : Completes e.P.a e.P.I V (matchesAt e d m))
    (hy : M.mem y e.P.X) (move : MovedDiagram M.omega e.P.a e.L e.W V x y) :
    IU4102.row e.P.O j.v y ↔ decided e d j := by
  have g := (stages e loc hd (readAt j)).1
  have r := (g.1.2.2.2.2.2.2 d hd g.2 x fx).2 (by simp [ReadTime,readAt,nz])
  have c := completes_mono (chain_pre (inside_matches e d) (step_pre e loc hd) later) com
  simpa only [readAt,hi_cp,decided] using agrees_sound trees act hx hy c move r

theorem core_window (loc : Local e) (hd : M.mem d e.P.X) (fx : IU4102.val e.F d x)
    (hx : M.mem x e.P.X) {C : M.obj} (basis : Refined e.P C e.R)
    (trees : AddressTrees M.omega e.P.a e.L e.W) (j : N M)
    {V : M.obj} (act : TreeAction M.omega e.P.a e.L e.W V)
    (com : Completes e.P.a e.P.I V (matchesAt e d (S (coreAt j))))
    (hy : M.mem y e.P.X) (move : MovedDiagram M.omega e.P.a e.L e.W V x y) :
    M.mem y (read M e.U j.v) := by
  have g := (stages e loc hd (coreAt j)).1
  have ct : CoreTime (coreAt j) := by simp [CoreTime,coreAt]
  have c := (g.1.2.2.2.1 ct).1
  have r := (g.1.2.2.2.2.2.2 d hd g.2 x fx).1 ct
  have h := c y (checked_sound basis trees act hx hy com move r)
  simpa only [coreAt,hi_cp] using h

def ReadsAll (d y : M.obj) :=
  M.mem y e.P.X ∧ ∀ j : N M, IU4102.row e.P.O j.v y ↔ decided e d j

def point (d : M.obj) := pick M.empty (ReadsAll e d)

theorem point_code {d : Γ → M.obj} (dd : V A d) :
    V A (fun t => point e (d t)) := by
  apply V.pick (V.const M.empty)
  let y := V.last A
  apply D.and (y.mem (V.const e.P.X))
  apply D.allN
  let j := Num.norm (V.last A.up)
  exact (IU4101RawNameCircuit.row_code (V.const e.P.O) y.up j).iff (decided_code e dd.up.up j)

theorem point_unique (h : ReadsAll e d y) : point e d = y := by
  apply pick_spec h
  intro z u
  apply e.P.old.2.2 _ _ u.1 h.1
  intro i iw
  let j : N M := ⟨i,iw⟩
  exact (u.2 j).trans (h.2 j).symm

/-- The same graph of the source preparation is used by every step. -/
structure Data (C D₀ J : M.obj) : Prop where
  basis : Refined e.P C e.R
  trees : AddressTrees M.omega e.P.a e.L e.W
  source : IU4102.graph e.F (IU4102.el e.P.X) (IU4102.el e.P.X)
  bank : ∀ y, M.mem y e.P.X → (M.mem y D₀ ↔ ∀ j : N M, M.mem y (read M e.U j.v))
  diagram : ∃ H Q T A₀ G K Z F' Y p,
    FixedDiagram M.omega e.P.a e.L H e.E Q e.W T A₀ G K Z e.P.X e.B F' J Y p e.P.O ∧
    IU4102.tower M.omega e.P.a e.L H e.E Q

variable {C D₀ J : M.obj}

theorem realize (b : Data e C D₀ J) (loc : Local e) (hd : M.mem d e.P.X)
    (fx : IU4102.val e.F d x) :
    ReadsAll e d (point e d) ∧ M.mem (point e d) D₀ ∧ IU4102.meet J e.P.a x (point e d) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,diagram,tw⟩ := b.diagram
  have hx := (IU4103.typed b.source fx).2
  obtain ⟨act,com⟩ := action_spec e loc hd
  obtain ⟨r,g,_,_,mv,eq⟩ :=
    diagram.reindex e.P.H e.P.hw b.trees.height b.trees.ladders tw act
  obtain ⟨y,v⟩ := IU4103.total g hx
  have hy := (IU4103.typed g v).2
  have move := ((mv x y).mp v).2
  have ok : ReadsAll e d y := ⟨hy,fun j =>
    stable_atom e loc hd fx hx b.trees j (IU823FO.refl _) act (com (readAt j)) hy move⟩
  rw [point_unique e ok]
  exact ⟨ok,(b.bank y hy).mpr (fun j => core_window e loc hd fx hx b.basis b.trees j act
    (com (coreAt j)) hy move),eq _ _ v⟩

theorem basis_presentation (b : Data e C D₀ J) (loc : Local e) :
    Presented e.R e.P.X (fun d i => IU4102.row e.R i.v (point e d)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,diagram,tw⟩ := b.diagram
  have obs := seen_presented b.basis diagram tw b.trees.ladders b.trees.height
  have pos : Presented e.R e.P.X (fun d j => IU4102.row e.P.O j.v (point e d)) := by
    refine (decided_presented e b.basis obs).congr (fun d hd j => ?_)
    obtain ⟨_,fx⟩ := IU4103.total b.source hd
    exact ((realize e b loc hd fx).1.2 j).symm
  let atom (a : N M) := lo (pred (look (lo a) (hi a)))
  let sign (a : N M) := hi (pred (look (lo a) (hi a))) = 0
  have p := pos.pull (f:=atom) (fun a => (a.lo.look a.hi).pred.lo)
  have s := Presented.static e.P b.basis (B:=sign) (fun a => (a.lo.look a.hi).pred.hi.eq (Num.const 0))
  have z := ((s.neg.or p).and (s.or p.neg)).all_where
    (Rel:=fun q a => q = lo a ∧ hi a < lo q ∧ look q (hi a) ≠ 0)
    (fun q a => (q.eq a.lo).and ((a.hi.lt q.lo).and ((q.look a.hi).eq (Num.const 0)).neg))
  refine z.congr (fun d hd q => ?_)
  obtain ⟨_,fx⟩ := IU4103.total b.source hd
  have hy := (realize e b loc hd fx).1.1
  rw [b.basis.rows,and_iff_right hy]
  constructor
  · intro f k kh nz
    have v := f (cp q k) ⟨(lo_cp _ _).symm,by simpa using kh,by simpa using nz⟩
    rw [b.basis.signed_rows,and_iff_right hy]
    simp only [atom,sign,lo_cp,hi_cp] at v
    unfold signed
    split
    · rename_i h
      exact v.1.resolve_left (fun u => u h)
    · rename_i h
      exact v.2.resolve_left h
  · rintro f a ⟨rfl,kh,nz⟩
    have h := f _ kh nz
    rw [b.basis.signed_rows,and_iff_right hy] at h
    unfold signed at h
    unfold atom sign
    split at h
    · rename_i v
      exact ⟨.inr h,.inl v⟩
    · rename_i v
      exact ⟨.inl v,.inr h⟩

theorem compare_all (b : Data e C D₀ J) {x y u v cut : M.obj}
    (le : IU4102.le cut e.P.a) (hx : M.mem x e.P.X) (hy : M.mem y e.P.X)
    (hu : M.mem u e.P.X) (hv : M.mem v e.P.X)
    (xu : IU4102.meet J e.P.a x u) (yv : IU4102.meet J e.P.a y v) :
    IU4102.meet J cut x y ↔ IU4102.meet J cut u v := by
  obtain ⟨_,_,_,_,_,_,_,F,_,_,diagram,_⟩ := b.diagram
  have ia (i : M.obj) (ic : M.mem i cut) : M.mem i e.P.a := by
    rcases le with h|rfl
    · exact b.trees.height.1 _ h _ ic
    · exact ic
  have key (i : M.obj) (hi : M.mem i e.P.a) (z t : M.obj) (hz : M.mem z e.P.X)
      (ht : M.mem t e.P.X) : IU4102.rel J i z t ↔ LabelAgree F i z t := by
    rw [diagram.atRank i z t hi,diagram.comparison i z t hi]
    exact ⟨fun h => h.2.2,fun h => ⟨hz,ht,h⟩⟩
  constructor
  · intro h i ic
    have a := ia i ic
    exact (key i a u v hu hv).mpr (labelTrans diagram.labels
      (labelSymm ((key i a x u hx hu).mp (xu i a)))
      (labelTrans diagram.labels ((key i a x y hx hy).mp (h i ic))
        ((key i a y v hy hv).mp (yv i a))))
  · intro h i ic
    have a := ia i ic
    exact (key i a x y hx hy).mpr (labelTrans diagram.labels
      ((key i a x u hx hu).mp (xu i a))
      (labelTrans diagram.labels ((key i a u v hu hv).mp (h i ic))
        (labelSymm ((key i a y v hy hv).mp (yv i a)))))

/-- One model graph into D, not a family of choices indexed by cuts.
Its kernel at every cut is exactly the kernel of the source preparation
at that cut, including on pairs outside D. -/
theorem actual_graph (b : Data e C D₀ J) (loc : Local e) :
    ∃ g, IU4102.graph g (IU4102.el e.P.X) (IU4102.el D₀) ∧
      IU4101.Borel M.omega e.R e.R g ∧
      ∀ cut, IU4102.le cut e.P.a → ∀ d t x y u v,
        IU4102.val e.F d x → IU4102.val e.F t y → IU4102.val g d u → IU4102.val g t v →
        (IU4102.meet J cut x y ↔ IU4102.meet J cut u v) := by
  have dest (z : M.obj) (hz : M.mem z e.P.X) : M.mem (point e z) D₀ := by
    obtain ⟨_,fx⟩ := IU4103.total b.source hz
    exact (realize e b loc hz fx).2.1
  obtain ⟨g,graph,read⟩ := graph_exact e.P.X (P:=IU4102.el D₀) (point_code e (V.root M)) dest
  have borel := IU4101SecondPrefixRange.Borel_of_presented (fun d y a => (read d y).mp a)
    (basis_presentation e b loc)
  refine ⟨g,graph,borel,?_⟩
  intro cut ca d t x y u v dx ty du tv
  obtain ⟨hd,rfl⟩ := (read d u).mp du
  obtain ⟨ht,rfl⟩ := (read t v).mp tv
  obtain ⟨hu,_,hxu⟩ := realize e b loc hd dx
  obtain ⟨hv,_,hyv⟩ := realize e b loc ht ty
  exact compare_all e b ca (IU4103.typed b.source dx).2 (IU4103.typed b.source ty).2 hu.1 hv.1 hxu hyv

end IU4101Fusion
