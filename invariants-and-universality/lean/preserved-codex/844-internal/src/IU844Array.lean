import IU844Legal

namespace IU844
universe u
variable {M : Type u} [L.Structure M] {w : M}
set_option maxHeartbeats 19000000
set_option maxRecDepth 4800

def Internal₄ (R : M → M → M → M → Prop) : Prop :=
  ∀ {α : Type} {x y z u : (α → M) → M},
    TermD x → TermD y → TermD z → TermD u → PredD (fun v => R (x v) (y v) (z v) (u v))

def Row (w : M) (P : M → M → Prop) (f : M) : Prop :=
  Graph f w ∧ ∀ x y, App f x y → P x y

theorem ZF.row (zf : ZF M) {R : M → M → Prop} (d : Internal₂ R)
    (tot : ∀ i, i ∈ᵐ w → ∃! v, R i v) : ∃! f, Row w R f := by
  obtain ⟨f,hf,r⟩ := zf.graphOf R w d tot
  refine ⟨f,⟨hf,fun i k h => ((r i k).1 h).2⟩,?_⟩
  intro g hg
  refine zf.graph_ext hg.1 hf ?_
  intro i hi k
  rw [r,and_iff_right hi]
  refine ⟨hg.2 i k,?_⟩
  intro h
  obtain ⟨l,hl⟩ := hg.1.total hi
  exact (tot i hi).unique (hg.2 i l hl) h ▸ hl

theorem ZF.array (zf : ZF M) {R : M → M → M → M → Prop} (d : Internal₄ R)
    (tot : ∀ n k l, n ∈ᵐ w → k ∈ᵐ w → l ∈ᵐ w → ∃! v, R n k l v) :
    ∃ T, ∀ n k l v, n ∈ᵐ w → k ∈ᵐ w → l ∈ᵐ w → (Decode T n k l v ↔ R n k l v) := by
  let Q := fun n k => Row w (R n k)
  have dq : Internal₃ Q := by
    intro α a b c ha hb hc
    unfold Q Row
    repeat' first | apply d | apply FO.graph | in_step
  have tq : ∀ n k, n ∈ᵐ w → k ∈ᵐ w → ∃! f, Q n k f := by
    intro n k hn hk
    exact zf.row (fun hl hv => d (FO.const n) (FO.const k) hl hv)
      (fun l hl => tot n k l hn hk hl)
  let P := fun n => Row w (Q n)
  have dp : Internal₂ P := by
    intro α x y hx hy
    unfold P Row
    repeat' first | apply dq | apply FO.graph | in_step
  have tp : ∀ n, n ∈ᵐ w → ∃! f, P n f := by
    intro n hn
    exact zf.row (fun hk hv => dq (FO.const n) hk hv) (fun k hk => tq n k hn hk)
  obtain ⟨T,gt,rt⟩ := zf.graphOf P w dp tp
  refine ⟨T,?_⟩
  intro n k l v hn hk hl
  constructor
  · rintro ⟨a,b,ta,ab,bv⟩
    exact (((rt n a).1 ta).2.2 k b ab).2 l v bv
  · intro rv
    obtain ⟨a,ta⟩ := gt.total hn
    have pa := ((rt n a).1 ta).2
    obtain ⟨b,ab⟩ := pa.1.total hk
    have qb := pa.2 k b ab
    obtain ⟨u,bu⟩ := qb.1.total hl
    obtain rfl := (tot n k l hn hk hl).unique rv (qb.2 l u bu)
    exact ⟨a,b,ta,ab,bu⟩

/-- Missing or invalid names are read using the least valid integer.
The represented object at any valid name is left unchanged. -/
def Canonical (w : M) (N : M → M → Prop) (P : M → Prop) (k x : M) : Prop :=
  P x ∧ (N k x ∨ ((¬ ∃ y, P y ∧ N k y) ∧ ∃ j, j ∈ᵐ w ∧ N j x ∧
    ∀ i y, i ∈ᵐ w → P y → N i y → Sub j i))

theorem canonicalTotal (zf : ZF M) (hw : Omega w) {N : M → M → Prop} {P : M → Prop}
    (dN : Internal₂ N) (dP : Internal₁ P)
    (nonempty : ∃ j x, j ∈ᵐ w ∧ P x ∧ N j x)
    (unique : ∀ j x y, N j x → N j y → x = y) (k : M) :
    ∃! x, Canonical w N P k x := by
  by_cases valid : ∃ y, P y ∧ N k y
  · obtain ⟨x,px,nx⟩ := valid
    exact ⟨x,⟨px,.inl nx⟩,fun y r =>
      unique k y x (r.2.resolve_right (fun h => h.1 ⟨x,px,nx⟩)) nx⟩
  obtain ⟨B,hB⟩ := zf.sep (fun i => ∃ y, P y ∧ N i y) w (by
    repeat' first | apply dN | apply dP | in_step)
  obtain ⟨j,x,hj,hx,nx⟩ := nonempty
  obtain ⟨a,ha,min⟩ := zf.minimum hw (s := B) (fun i hi => ((hB i).1 hi).1)
    ⟨j,(hB j).2 ⟨hj,x,hx,nx⟩⟩
  obtain ⟨aw,u,pu,nu⟩ := (hB a).1 ha
  refine ⟨u,⟨pu,.inr ⟨valid,a,aw,nu,fun i y hi py ny => min i ((hB i).2 ⟨hi,y,py,ny⟩)⟩⟩,?_⟩
  rintro v ⟨pv,nv|⟨_,b,bw,bv,minb⟩⟩
  · exact absurd ⟨v,pv,nv⟩ valid
  · obtain rfl := zf.extSub (min b ((hB b).2 ⟨bw,v,pv,bv⟩)) (minb a u aw pu nu)
    exact unique a v u bv nu

theorem FO.canonical (w : M) {N P : M → M → Prop} (dN : Internal₂ N) (dP : Internal₂ P) :
    Internal₃ (fun n => Canonical w N (P n)) := by
  intro α n k x hn hk hx
  unfold Canonical Sub
  repeat' first | apply dN | apply dP | in_step

end IU844
