import IU873Stops
/-! Binary likelihood ratios of the padded image. A strict inequality
between the mass of a clopen approximation and the scaled fair mass
of an output cylinder persists at every later stage. -/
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

variable {F : Cells M} {w m n : N M} {v : Γ → N M}

theorem matchesVD (B : Real M) (r : RV A y) (p : Num A i) (t : Num A j)
    (n : Num A k) (m : Num A v) (a : RV A x) :
    D A fun z => matchesAt B (y z) (i z) (j z) (k z) (v z) (x z) := by
  apply D.and (t.lo.le m)
  apply D.and (inCylD a t)
  apply D.allN
  let u := Num.norm (V.last A)
  exact (u.lt n.up).imp
    (foundD (joinV (RV.const _) a.up) p.up u (bitD r.up u) m.up)

def readers (B : Real M) (p : N M) (t : Fn M) : Cells M :=
  fun w m => matchesAt B (unword w) p (t w) (lo w) m
def raw (B : Real M) (p : N M) : Cells M := readers B p (fun _ => cp 0 0)

theorem readersD (B : Real M) (p : N M) {t : Fn M} (d : Inside t) :
    CellsD (readers B p t) :=
  fun w m a => matchesVD B (unwordD w) (Num.const _) ((FnV.fixed d).call w) w.lo m a

theorem readersL (B : Real M) (p : N M) (t : Fn M) (w m : N M) :
    Local m (readers B p t w m) := matchesL _ _ _ _ _ _

theorem readersS (B : Real M) (p : N M) (t : Fn M) : Separate (readers B p t) := by
  intro w v m a f g l i u
  have h := ((matches_union _ _ _ _ _ _).mpr ⟨m,f⟩).2 i u
  exact h.symm.trans (((matches_union _ _ _ _ _ _).mpr ⟨m,g⟩).2 i (tll u l))

theorem readers_mono (B : Real M) (p : N M) (t : Fn M) (w : N M) (l : m ≤ n) (a) :
    readers B p t w m a → readers B p t w n a := matches_mono _ _ _ _ _ l a

theorem rawD (B : Real M) (p : N M) : CellsD (raw B p) :=
  readersD _ _ (graph_exists (Num.const _))

theorem freqD (f : CellsD F) (w : Num A i) (m : Num A j) :
    Num A fun z => size (F (i z) (j z)) (j z) := by
  apply countD; apply D.exR
  let a := RV.view (V.last A.up)
  exact ((Num.norm (V.last A)).up.eq (cylD a m.up.up)).and (f w.up.up m.up.up a)

def Excess (F : Cells M) (r s w m : N M) :=
  stretch (pow m) r < stretch (size (F w m) m) (plus (lo w) s)

theorem excessD (d : CellsD F) (r : Num A k) (s : Num A v) (w : Num A i) (m : Num A j) :
    D A fun z => Excess F (k z) (v z) (i z) (j z) :=
  (stretchD (stretchD (Num.const 1) m) r).lt
    (stretchD (freqD d w m) (w.lo.add s))

theorem excess_mono (d : CellsD F) (f : ∀ w m, Local m (F w m))
    (v : ∀ w {i j}, i ≤ j → ∀ a, F w i a → F w j a)
    {r s : N M} (l : m ≤ n) (h : Excess F r s w m) : Excess F r s w n := by
  obtain ⟨t,rfl⟩ := apart l
  have b : Region M (F w m) := fun a => d (Num.const _) (Num.const _) a
  have u := size_mono b (Q:=F w (plus m t)) (fun a => d (Num.const _) (Num.const _) a)
    (plus m t) (v w l)
  rw [size_scale b (f _ _)] at u
  have e := stretch_lt t h
  rw [stretch_swap (pow m),stretch_swap (size _ _)] at e
  unfold Excess pow
  rw [stretch_assoc]
  exact tll e (stretch_mono _ u)

def High (B : Real M) (p r w : N M) := ∃ m, Excess (raw B p) r 0 w m
def BoundedBy (B : Real M) (p r : N M) (a : Real M) := ∀ n, ¬ High B p r (Cyl a n)
def Typical (B : Real M) (a : Real M) := ∀ p, ∃ r, BoundedBy B p r a

theorem highD (B : Real M) (p : Num A k) (r : Num A j) (w : Num A i) :
    D A fun z => High B (k z) (j z) (i z) := by
  apply D.exN
  let m := Num.norm (V.last A)
  apply Num.lt (stretchD (stretchD (Num.const 1) m) r.up)
  apply stretchD _ (w.up.lo.add (Num.const 0))
  apply countD; apply D.exR
  let a := RV.view (V.last A.up.up)
  exact ((Num.norm (V.last A.up)).up.eq (cylD a m.up.up)).and
    (matchesVD B (unwordD w.up.up.up) p.up.up.up (Num.const _) w.up.up.up.lo m.up.up a)

theorem boundedD (B : Real M) (p : Num A k) (r : Num A j) (a : RV A x) :
    D A fun z => BoundedBy B (k z) (j z) (x z) := by
  apply D.allN
  exact (highD B p.up r.up (cylD a.up (Num.norm (V.last A)))).neg

theorem typicalD (B : Real M) : Region M (Typical B) := by
  intro Δ A x a
  apply D.allN; apply D.exN
  exact boundedD B (Num.norm (V.last A)).up (Num.norm (V.last A.up)) a.up.up

end IU873
