import IU841Difference
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}


theorem matchBinary (d : Data M) : Binary (matchCut d) := by
  obtain ⟨n,p,φ,eq⟩ := (defMatch d).code
  have hd : (Set.univ : Set M).Definable₂ Language.graph {z | matchCut d z.1 z.2} := by
    change Form.P (fun v : Fin 2 → M => matchCut d (v 0) (v 1))
    simp only [eq]
    exact scheme φ p 0 1
  intro α x y hx hy
  exact binaryOf hd hx hy

theorem supExists (h : d.Inputs K) (P : M → Prop) (pd : Form.Formula1 P)
    (b : M) (nb : d.num b) (bound : ∀ x, P x → d.num x ∧ le x b) :
    ∃ v, d.supV P v := by
  have z := zf842 h.zf
  obtain ⟨C,hC⟩ := z.namedCuts
  have hd : (Set.univ : Set M).Definable₁ Language.graph
      {a | ∃ x, P x ∧ matchCut d x a} := by
    change Form.P (fun u : Fin 1 → M => ∃ x, P x ∧ matchCut d x (u 0))
    apply Form.ex
    exact Form.both (pd (Form.varAt _)) (matchBinary d (Form.varAt _) (Form.varAt _))
  obtain ⟨L,hL⟩ := h.zf.separation _ hd C
  obtain ⟨t,bt,_⟩ := matchExists h nb
  obtain ⟨s,es⟩ := z.supMass L ⟨t,bt.2.1⟩ (by
    intro a ha
    obtain ⟨_,x,px,mx⟩ := (hL _).mp ha
    exact ⟨mx.2.1,(matchOrder h mx bt).mp (bound x px).2⟩)
  obtain ⟨v,vs,_⟩ := matchBack h s.ok
  refine ⟨v,((matchIff h).mp vs).choose,?_,?_⟩
  · intro x px
    obtain ⟨a,mx,_⟩ := matchExists h (bound x px).1
    exact (matchOrder h mx vs).mpr fun i hi =>
      (es i).mpr ⟨a,(hL a).mpr ⟨(hC _).mpr mx.2.1,x,px,mx⟩,hi⟩
  · intro y ny gy
    obtain ⟨u,yu,_⟩ := matchExists h ny
    apply (matchOrder h vs yu).mpr
    intro i hi
    obtain ⟨a,ha,ia⟩ := (es _).mp hi
    obtain ⟨_,x,px,mx⟩ := (hL _).mp ha
    exact (matchOrder h mx yu).mp (gy _ px) i ia

theorem tvExists (h : d.Inputs K) (A B : M) (pa : d.prob d.Y A) (pb : d.prob d.Y B) :
    ∃ v, d.tv A B v := by
  apply supExists h _ _ d.I h.unitCode.1
  · rintro v ⟨a,x,y,ax,ay,p|p⟩
    · have t := (regularity h).mono B pb.1 _ _ _ _ ay pb.2 (apTyped pb.1.1.1 ay).1
      exact ⟨p.2.1,Data.num_le_trans p.2.2.1 p.2.1 (plusBelow h p) t⟩
    · have t := (regularity h).mono A pa.1 _ _ _ _ ax pa.2 (apTyped pa.1.1.1 ax).1
      exact ⟨p.2.1,Data.num_le_trans p.2.2.1 p.2.1 (plusBelow h p) t⟩
  · intro α x hx
    apply Form.ex
    apply Form.ex
    apply Form.ex
    apply Form.both (Form.apDef (Form.param _) (Form.varAt _) (Form.varAt _))
    apply Form.both (Form.apDef (Form.param _) (Form.varAt _) (Form.varAt _))
    exact Form.either (Form.plusDef d (Form.varAt _) (Form.liftV (Form.liftV
      (Form.liftV hx))) (Form.varAt _)) (Form.plusDef d (Form.varAt _)
        (Form.liftV (Form.liftV (Form.liftV hx))) (Form.varAt _))

theorem boxOne (h : d.Inputs K) {u t : M} (ax : d.within u x t) (ay : d.within u y t)
    (p : d.plus x v y) : le v t := by
  obtain ⟨a,ua,_⟩ := ax
  obtain ⟨b,ub,bt⟩ := ay
  obtain ⟨A,fA⟩ := realize h ua.2.1
  obtain ⟨B,fB⟩ := realize h ub.2.1
  obtain ⟨U,fU⟩ := realize h ua.1
  obtain ⟨X,fX⟩ := realize h p.1
  obtain ⟨Y,fY⟩ := realize h p.2.2.1
  obtain ⟨V,fV⟩ := realize h p.2.1
  have ex := (fitsSum h (hx := ua.1) (hy := ua.2.1) (hv := p.1) fU fA fX).mp ua
  have ey := (fitsSum h (hx := ua.1) (hy := ub.2.1) (hv := p.2.2.1) fU fB fY).mp ub
  have ev := (fitsSum h (hx := p.1) (hy := p.2.1) (hv := p.2.2.1) fX fV fY).mp p
  have e : A + V = B := add_left_cancel (a := U)
    ((add_assoc U A V).symm.trans ((congrArg (· + V) ex).trans (ev.trans ey.symm)))
  exact Data.num_le_trans ub.2.1 p.2.1 ((valLe h fV fB).mpr
    ((le_add_of_nonneg_left (Mass.nn A)).trans e.le)) bt

theorem numeric (h : d.Inputs K) : d.Numeric :=
  ⟨fun _ => plusZero h,fun _ _ _ _ _ hx hy p =>
    p.elim (boxOne h hx hy) (boxOne h hy hx),distExists h,tvExists h,fun _ _ _ => swapAdd h⟩

theorem plusUnique (h : d.Inputs K) {u : M} (p : d.plus x y v) (q : d.plus x y u) : v = u := by
  obtain ⟨a,fa⟩ := realize h p.1
  obtain ⟨b,fb⟩ := realize h p.2.1
  obtain ⟨c,fc⟩ := realize h p.2.2.1
  obtain ⟨e,fe⟩ := realize h q.2.2.1
  obtain rfl := (fitsSum h (hx := p.1) (hy := p.2.1) (hv := p.2.2.1) fa fb fc).mp p
  obtain rfl := (fitsSum h (hx := p.1) (hy := p.2.1) (hv := q.2.2.1) fa fb fe).mp q
  exact graphUnique h fc fe

theorem plusCancel (h : d.Inputs K) {u : M} (p : d.plus x y v) (q : d.plus x u v) : y = u := by
  obtain ⟨a,fa⟩ := realize h p.1
  obtain ⟨b,fb⟩ := realize h p.2.1
  obtain ⟨c,fc⟩ := realize h p.2.2.1
  obtain ⟨e,fe⟩ := realize h q.2.1
  have t := (fitsSum h (hx := p.1) (hy := p.2.1) (hv := p.2.2.1) fa fb fc).mp p
  have r := (fitsSum h (hx := p.1) (hy := q.2.1) (hv := p.2.2.1) fa fe fc).mp q
  obtain rfl := add_left_cancel (t.trans r.symm)
  exact graphUnique h fb fe
end
end IU841.Link
