import IU873Transfer
/-! Disjoint dyadic charging in the model. At each internal finite
depth, a finite family of disjoint events can be compared term by term.
All indexing bounds and open approximations are internal. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4400000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}

variable {j k : Γ → N M} {y : Γ → Real M}
open IU873.Machine (matchesAt matchesD matchesL matches_mono matches_union preimage Found foundD padded paddedD totalCount spillCount Spill spillR Passed Leak Crosses)

abbrev Cells (M : Model.{u}) := N M → N M → Real M → Prop

def CellsD (F : Cells M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {x : Γ → Real M},
    Num A i → Num A j → RV A x → D A (fun t => F (i t) (j t) (x t))

def Coherent (F : Cells M) :=
  CellsD F ∧ (∀ w m, Local m (F w m)) ∧
    ∀ m a w v, F w m a → F v m a → w = v

def batch (F : Cells M) (m n : N M) (a : Real M) := ∃ w, w < n ∧ F w m a

variable {F G : Cells M} {m n : N M}

theorem batchD (d : CellsD F) (u : Num A i) (v : Num A j) (a : RV A x) :
    D A (fun t => batch F (i t) (j t) (x t)) := by
  apply D.exN
  let w := Num.norm (V.last A)
  exact (w.lt v.up).and (d w u.up a.up)

theorem batchR (d : CellsD F) (m n : N M) : Region M (batch F m n) :=
  fun a => batchD d (Num.const _) (Num.const _) a

theorem batchL (d : Coherent F) (m n : N M) : Local m (batch F m n) :=
  fun a b t ⟨w,g,r⟩ => ⟨w,g,d.2.1 _ _ a b t r⟩

theorem batchSize (d : CellsD F) (m : N M) (h : Num A i) :
    Num A (fun t => size (batch F m (i t)) m) := by
  apply countD
  apply D.exR
  let a := RV.view (V.last A.up)
  let z := (Num.norm (V.last A)).up
  exact (z.eq (cylD a (Num.const _))).and (batchD d (Num.const _) h.up.up a)

theorem blank {P : Real M → Prop} (n : N M) (e : ∀ a, P a → False) :
    size P n = 0 :=
  Card.value (Card.zero (P:=slice P n) (fun _ ⟨_,_,t⟩ => e _ t))

theorem batch_zero (F : Cells M) (m : N M) : size (batch F m 0) m = 0 :=
  blank _ fun _ ⟨_,u,_⟩ => lt0 _ u

theorem batch_step (h : Coherent F) (m n : N M) :
    size (batch F m (S n)) m = plus (size (batch F m n) m) (size (F n m) m) := by
  apply size_add (batchR h.1 _ _) (fun a => h.1 (Num.const _) (Num.const _) a)
    (batchL h _ _)
  · rintro a ⟨w,t,b⟩ v
    exact ne_of_lt t (h.2.2 m a w n b v)
  intro a
  constructor
  · rintro ⟨w,l,u⟩
    rcases ltS.mp l with rfl|e
    · exact .inr u
    exact .inl ⟨w,e,u⟩
  rintro (⟨w,l,u⟩|v)
  · exact ⟨w,trans l (next _),u⟩
  exact ⟨n,next n,v⟩

theorem batch_compare (f : Coherent F) (g : Coherent G) (m r s : N M)
    (h : ∀ w, stretch (size (F w m) m) r ≤ stretch (size (G w m) m) s) (n : N M) :
    stretch (size (batch F m n) m) r ≤ stretch (size (batch G m n) m) s := by
  apply D.ind (r:=fun i => stretch (size (batch F m i) m) r ≤
    stretch (size (batch G m i) m) s) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (stretchD (batchSize f.1 m i) (Num.const _)).le
      (stretchD (batchSize g.1 m i) (Num.const _))
  · rw [batch_zero,batch_zero,zero_stretch,zero_stretch];exact refl _
  intro i v
  rw [batch_step f,batch_step g,stretch_add,stretch_add]
  exact sum_mono v (h i)

def Swept (F : Cells M) (a : Real M) := ∃ w m, F w m a

theorem thin_charges (f : Coherent F) (g : Coherent G) (r s : N M)
    (mono : ∀ w {m n}, m ≤ n → ∀ a, F w m a → F w n a)
    (h : ∀ w m, stretch (size (F w m) m) r ≤ stretch (size (G w m) m) s)
    (b : ∀ m, stretch (size (batch G m m) m) s ≤ pow m) :
    Thin (Swept F) r := by
  apply pack_thin (F:=fun i => batch F i i) (fun v a => batchD f.1 v v a)
    (fun _ => batchL f _ _) _ (fun m =>
      ll (batch_compare f g m r s (fun w => h w m) m) (b m))
  · rintro a ⟨w,m,t⟩
    exact ⟨plus (S w) m,w,tll (next _) (leP _ _),mono _ (leQ _ _) _ t⟩
  rintro i j t a ⟨w,u,v⟩
  exact ⟨w,tll u t,mono _ t _ v⟩

end IU873
