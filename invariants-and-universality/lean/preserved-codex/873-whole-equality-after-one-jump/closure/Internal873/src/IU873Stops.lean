import IU873Charges
/-! First successful binary prefixes, with canonical names and no
counting multiplicities. These are tests of the image measure, independent
of the computational search for the least successful approximation. -/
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

variable {P : N M → Prop} {w v m : N M}

def Stop (P : N M → Prop) (w : N M) :=
  Level (lo w) w ∧ P w ∧ ∀ i, i < lo w → ¬ P (Cyl (unword w) i)

theorem stopD (d : LocalPred M P) (t : Num A i) : D A (fun z => Stop P (i z)) := by
  apply D.and (levelD t.lo t)
  apply D.and (d t)
  apply D.allN
  let n := Num.norm (V.last A)
  exact (n.lt t.up.lo).imp (d (cylD (unwordD t.up) n)).neg

theorem stop_exists (d : LocalPred M P) (a : Real M) (h : ∃ i, P (Cyl a i)) :
    ∃ i, Stop P (Cyl a i) := by
  obtain ⟨i,b,t⟩ := IU823FO.Machine.least (P:=fun i => P (Cyl a i))
    (d (cylD (RV.const a) (Num.norm (V.root M)))) h
  refine ⟨i,?_⟩
  have e : lo (Cyl a i) = i := lo_tab _ _
  rw [Stop,e]
  refine ⟨⟨a,rfl⟩,b,fun j u => ?_⟩
  rw [← cyl_eq ((agreeCyl (unword_cyl (Cyl a i))).mono (.inr u))]
  exact t j u

theorem no_shorter (t : Stop P w) (u : Stop P v) (l : lo w < lo v)
    (h : Agree (unword w) (unword v) (lo w)) : False := by
  apply u.2.2 (lo w) l
  rw [← cyl_eq h,cyl_unword t.1]
  exact t.2.1

def Separate (F : Cells M) :=
  ∀ w v m a, F w m a → F v m a → lo w ≤ lo v →
    Agree (unword w) (unword v) (lo w)

theorem stop_unique {F : Cells M} (s : Separate F) (t : Stop P w) (u : Stop P v)
    (a : Real M) (f : F w m a) (g : F v m a) : w = v := by
  rcases total (lo w) (lo v) with (e|l)|l
  · have d := cyl_eq (s _ _ _ _ f g (.inl e))
    rw [cyl_unword t.1,e,cyl_unword u.1] at d
    exact d
  · exact (no_shorter t u l (s _ _ _ _ f g (.inr l))).elim
  exact (no_shorter u t l (s _ _ _ _ g f (.inr l))).elim

def windows (M : Model.{u}) : Cells M := fun w _ a => InCyl a w
theorem windowsD (M : Model.{u}) : CellsD (windows M) := fun w _ a => inCylD a w
theorem windowsL (w m : N M) (l : lo w ≤ m) : Local m (windows M w m) :=
  fun _ _ e t => t.transfer (e.mono l)
theorem windowsS (M : Model.{u}) : Separate (windows M) := by
  intro w v m a f g l i t
  exact (((unword_cyl w).same f) _ t).trans ((g.same (unword_cyl v)) _ (tll t l))

theorem window_size (l : lo w ≤ m) :
    stretch (size (windows M w m) m) (lo w) = pow m := by
  let U := fun a => InCyl a w
  have d : Region M U := fun a => inCylD a (Num.const w)
  have e : size U (lo w) = 1 := by
    apply Card.value
    apply Card.one (a:=Cyl (unword w) (lo w))
    intro x
    refine ⟨?_,fun t => ⟨_,t,unword_cyl w⟩⟩
    rintro ⟨a,rfl,v⟩
    exact cyl_eq (v.same (unword_cyl w))
  obtain ⟨k,rfl⟩ := apart l
  change stretch (size U (plus (lo w) k)) (lo w) = _
  rw [size_scale d (windowsL w _ (refl _)),e,stretch_swap,← stretch_assoc]
  rfl

def Active (P : N M → Prop) (Q : N M → N M → Prop) (w m : N M) :=
  Stop P w ∧ lo w ≤ m ∧ Q w m
def selectCells (P : N M → Prop) (Q : N M → N M → Prop) (F : Cells M) : Cells M :=
  fun w m a => Active P Q w m ∧ F w m a
def GateD (Q : N M → N M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M},
    Num A i → Num A j → D A (fun z => Q (i z) (j z))

variable {Q : N M → N M → Prop} {F G : Cells M}

theorem select_coherent (p : LocalPred M P) (q : GateD Q) (f : CellsD F)
    (l : ∀ w m, lo w ≤ m → Local m (F w m)) (s : Separate F) :
    Coherent (selectCells P Q F) :=
  ⟨fun w m a => ((stopD p w).and ((w.lo.le m).and (q w m))).and (f w m a),
    fun _ _ a b e t => ⟨t.1,l _ _ t.1.2.1 a b e t.2⟩,
    fun _ a _ _ t u => stop_unique s t.1.1 u.1.1 a t.2 u.2⟩

theorem selected_budget (p : LocalPred M P) (q : GateD Q)
    (f : CellsD F) (fl : ∀ w m, lo w ≤ m → Local m (F w m)) (fs : Separate F)
    (g : CellsD G) (gl : ∀ w m, lo w ≤ m → Local m (G w m)) (gs : Separate G)
    (r s : N M) (qm : ∀ w {m n}, m ≤ n → Q w m → Q w n)
    (fm : ∀ w {m n}, m ≤ n → ∀ a, F w m a → F w n a)
    (h : ∀ w m, Active P Q w m → stretch (size (F w m) m) r ≤ stretch (size (G w m) m) s)
    (b : ∀ m, stretch (size (batch (selectCells P Q G) m m) m) s ≤ pow m) :
    Thin (Swept (selectCells P Q F)) r := by
  apply thin_charges (select_coherent p q f fl fs) (select_coherent p q g gl gs) r s _ _ b
  · rintro w i j t a ⟨⟨u,v,y⟩,l⟩
    exact ⟨⟨u,ll v t,qm w t y⟩,fm _ t _ l⟩
  intro w m
  by_cases a : Active P Q w m
  · have e (V : Cells M) : selectCells P Q V w m = V w m :=
      funext fun _ => propext (and_iff_right a)
    rw [e F,e G]
    exact h w m a
  rw [blank _ (fun _ t => a t.1),zero_stretch]
  exact zle _

theorem trivial_budget (h : Coherent F) (m : N M) :
    stretch (size (batch F m m) m) 0 ≤ pow m := by
  rw [stretch_zero]
  exact size_le (batchR h.1 _ _) _

end IU873
