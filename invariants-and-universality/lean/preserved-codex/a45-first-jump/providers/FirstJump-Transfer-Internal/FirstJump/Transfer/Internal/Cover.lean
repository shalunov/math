import FirstJump.Transfer.Internal.Intervals

/-! Longest-interval selection and a uniform covering bound. Both the mesh
and the number of considered intervals are internal to the ZF model. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {a : Γ → Real M} {b : Γ → N M}
  {i j k n t : N M} {p e : N M → Prop} {x y d : Fn M} {v w : Real M}

def selected (p : N M → Prop) (v : Real M) (i : N M) := p i ∧ bit v i = 1
def unionBand (p : N M → Prop) (x d : Fn M) (t : N M) :=
  ∃ i, p i ∧ band (x i) (d i) t
def part (e : N M → Prop) (x d t : N M) := e t ∧ band x d t
def paid (p e : N M → Prop) (x d : Fn M) (t : N M) :=
  e t ∧ unionBand p x d t

theorem selectD (h : LocalPred M p) (r : RV A a) (s : Num A b) :
    D A (fun z => selected p (a z) (b z)) :=
  (h s).and ((bitD r s).eq (Num.const _))

theorem unionD (h : LocalPred M p) (u : Inside x) (g : Inside d)
    (r : RV A a) (s : Num A b) :
    D A (fun z => unionBand (selected p (a z)) x d (b z)) := by
  apply D.exN
  let i := Num.norm (V.last A)
  exact (selectD h r.up i).and (bandD ((FnV.fixed u).call i) ((FnV.fixed g).call i) s.up)

theorem selectL (h : LocalPred M p) (v : Real M) : LocalPred M (selected p v) :=
  fun t => selectD h (RV.const _) t
theorem unionL (h : LocalPred M p) (u : Inside x) (g : Inside d) :
    LocalPred M (unionBand p x d) := by
  intro Γ A b s
  apply D.exN
  let i := Num.norm (V.last A)
  exact (h i).and (bandD ((FnV.fixed u).call i) ((FnV.fixed g).call i) s.up)
theorem unionB (h : Bounded p) (u : Inside x) (g : Inside d) :
    Bounded (unionBand p x d) := by
  obtain ⟨m,r⟩ := h
  obtain ⟨b,e⟩ := finite_bound u m
  obtain ⟨c,f⟩ := finite_bound g m
  refine ⟨plus b c,?_⟩
  rintro z ⟨i,a,_,t⟩
  exact tll t (sum_mono (e i (r i a)) (f i (r i a)))
theorem unionC (h : LocalPred M p) (b : Bounded p) (u : Inside x) (g : Inside d) :
    Card (unionBand p x d) (count (unionBand p x d)) :=
  counted (unionL h u g) (unionB b u g)
theorem partC (r : LocalPred M e) (x d : N M) :
    Card (part e x d) (count (part e x d)) :=
  counted (fun a => (r a).and (bandL _ _ a)) ⟨plus x d,fun _ u => u.2.2⟩
theorem paidC (r : LocalPred M e) (h : LocalPred M p) (b : Bounded p)
    (u : Inside x) (g : Inside d) : Card (paid p e x d) (count (paid p e x d)) := by
  obtain ⟨m,l⟩ := unionB b u g
  exact counted (fun a => (r a).and (unionL h u g a)) ⟨m,fun _ t => l _ t.2⟩
theorem selectB (h : Bounded p) (v : Real M) : Bounded (selected p v) :=
  let ⟨n,l⟩ := h
  ⟨n,fun i e => l i e.1⟩

def wide (k : N M) (d : Fn M) (i : N M) := stretch (d i) k
theorem wideIn (g : Inside d) (k : N M) : Inside (wide k d) :=
  graph_exists (stretchD ((FnV.fixed g).call (Num.norm (V.root M))) (Num.const _))

/-- The selected block pays for itself. The index set left for the induction
is an actual real in the model and vanishes on the selected block. -/
theorem remove (a : LocalPred M p) (u : Inside x) (g : Inside d)
    (i : N M) (v : Real M) :
    ∃ w : Real M, ∀ j, selected p w j ↔ selected p v j ∧ ¬touches (x i) (d i) (x j) (d j) := by
  let q := fun j => selected p v j ∧ ¬touches (x i) (d i) (x j) (d j)
  have h : LocalPred M q := fun j => (selectL a v j).and (touchesL u g i j).neg
  obtain ⟨w,z⟩ := mask h
  exact ⟨w,fun j => ⟨fun b => (z j).mp b.2,fun b => ⟨b.1.1,(z j).mpr b⟩⟩⟩

theorem pay_step (a : LocalPred M p) (b : Bounded p) (r : LocalPred M e)
    (u : Inside x) (g : Inside d) (s : selected p v i)
    (h : ∀ j, selected p w j ↔ selected p v j ∧ ¬touches (x i) (d i) (x j) (d j)) :
    plus (count (part e (x i) (d i))) (count (paid (selected p w) e x d)) ≤
      count (paid (selected p v) e x d) := by
  have c := paidC r (selectL a w) (selectB b w) u g
  have k := (partC r (x i) (d i)).add c
    (T:=fun t => part e (x i) (d i) t ∨ paid (selected p w) e x d t)
    (by
      rintro t f ⟨_,j,hj,ht⟩
      exact ((h j).mp hj).2 (apart_bands f.2 ht)) (fun _ => Iff.rfl)
  apply k.subset (paidC r (selectL a v) (selectB b v) u g)
  rintro t (f|⟨f,j,hj,ht⟩)
  · exact ⟨f.1,i,s,f.2⟩
  exact ⟨f,j,((h j).mp hj).1,ht⟩

theorem cover_step (a : LocalPred M p) (b : Bounded p) (y' : Inside y)
    (g : Inside d) (s : selected p v i) (ho : Ordered k x y p)
    (hmax : ∀ j, selected p v j → d j ≤ d i)
    (h : ∀ j, selected p w j ↔ selected p v j ∧ ¬touches (x i) (d i) (x j) (d j)) :
    count (unionBand (selected p v) y (wide k d)) ≤
      plus (three (stretch (d i) k)) (count (unionBand (selected p w) y (wide k d))) := by
  have t := wideIn g k
  apply ll _ (monoL _ (triple_le (y i) (stretch (d i) k)))
  apply union_count (unionC (selectL a v) (selectB b v) y' t) (triple_card _ _)
    (unionC (selectL a w) (selectB b w) y' t) (tripleL _ _) (unionL (selectL a w) y' t)
  rintro z ⟨j,hj,ht⟩
  by_cases d' : touches (x i) (d i) (x j) (d j)
  · exact .inl (cluster ho s.1 hj.1 (hmax j hj) d' ht)
  exact .inr ⟨j,(h j).mpr ⟨hj,d'⟩,ht⟩

end FirstJump.Transfer.Internal
