import IU221Saturate
open IU16410 IU823FO IU821FO IU222FO
noncomputable section
namespace IU221FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}
variable {I e a Y F H : M.obj}


def Presents (I e a F : M.obj) (W C : Real M) :=
  ∀ x, ¬OpenAt W 0 x → ∃ w, Complete w (cell I e a F x) ∧
    ∀ i, bit w i = 1 ↔ OpenAt C i x

def test (W C : Real M) (i m : N M) (x y : Real M) :=
  ¬stage W 0 m x ∧ ¬stage W 0 m y ∧
    ∀ j k l, stage C (cp (cp 0 j) k) m x → stage C (cp (cp i j) l) m y → k = l

variable {W C : Real M} {r t z v : Real M} {n m : N M}

theorem testD (W C : Real M) (a : Num A i) (b : Num A j) (u : RV A x) (v : RV A y) :
    D A (fun t => test W C (i t) (j t) (x t) (y t)) := by
  unfold test
  repeat' first | with_reducible apply stageD | jl1
  · exact u.up.up.up
  · exact v.up.up.up

theorem test_move (a : Agree r t m) (b : Agree z v m)
    (h : test W C n m r z) : test W C n m t v :=
  ⟨(stageL _ _ _).neg _ _ a h.1,(stageL _ _ _).neg _ _ b h.2.1,
    fun j k l x y => h.2.2 j k l (stageL _ _ _ _ _ (rev a) x) (stageL _ _ _ _ _ (rev b) y)⟩

theorem test_down {j : N M} (le : j ≤ m) (h : test W C n m r z) : test W C n j r z :=
  ⟨fun u => h.1 (stage_mono le _ u),fun u => h.2.1 (stage_mono le _ u),
    fun i k l x y => h.2.2 i k l (stage_mono le _ x) (stage_mono le _ y)⟩

theorem digit {w x u : Real M} (d : ∀ i, bit w i = 1 ↔ OpenAt C i x)
    (h : Item w n u) (j k) : OpenAt C (cp (cp n j) k) x ↔ bit u j = k :=
  (d _).symm.trans (bit_one.trans (h _ _))

theorem comparison (p : Partition M Y) (f : Into M I Y F)
    (d : Presents I e a F W C) (h : ∀ m, test W C n m r t) :
    cell I e a F r = cell I e a F t := by
  obtain ⟨u,hx,x⟩ := d r (fun v => ((covered _ _ _).mp v).elim fun m e => (h m).1 e)
  obtain ⟨v,hy,y⟩ := d t (fun w => ((covered _ _ _).mp w).elim fun m e => (h m).2.1 e)
  obtain ⟨a',a₁,a₂⟩ := hx.1 0
  obtain ⟨b',b₁,b₂⟩ := hy.1 n
  have eq : a' = b' := by
    apply Real.by_bit
    intro j
    obtain ⟨k,e⟩ := (covered _ _ _).mp ((digit x a₁ j _).mpr rfl)
    obtain ⟨l,g⟩ := (covered _ _ _).mp ((digit y b₁ j _).mpr rfl)
    exact (h (plus k l)).2.2 j _ _ (stage_mono (leP _ _) _ e) (stage_mono (leQ _ _) _ g)
  rw [eq] at a₂
  exact disjoint p (cell_mem f e a r) (cell_mem f e a t) a₂ b₂

theorem same_tests (d : Presents I e a F W C) (u : ¬ OpenAt W 0 r)
    (v : ¬ OpenAt W 0 t) (eq : cell I e a F r = cell I e a F t) :
    ∃ n, ∀ m, test W C n m r t := by
  obtain ⟨a',hx,x⟩ := d r u
  obtain ⟨b',hy,y⟩ := d t v
  obtain ⟨z,hz,g⟩ := hx.1 0
  rw [eq] at g
  obtain ⟨n,hn⟩ := hy.2 z g
  exact ⟨n,fun _ => ⟨fun c => u (stage_open _ c),fun c => v (stage_open _ c),
    fun j k l a b => ((digit x hz j k).mp (stage_open _ a)).symm.trans
      ((digit y hn j l).mp (stage_open _ b))⟩⟩

/-- Translating a small coded cover by any internal tape preserves its budget. -/
theorem translate_thin {P : Real M → Prop} (h : Thin P n) (z : Real M) :
    Thin (fun x => P (addBits x z)) n := by
  obtain ⟨E,e,d⟩ := h
  let Q (_ : N M) (w : N M) := ∀ x, InCyl x w → stage E n (lo w) (addBits x z)
  let a := RV.view (V.last (base M))
  let w := (Num.norm (V.root M)).hi
  obtain ⟨B,b⟩ := mark_set Q (allR ((inCylD a w.up).imp (stageD (RV.const _)
    (Num.const _) w.up.lo (addD a (RV.const _)))))
  refine ⟨B,(bound_iff _ _).mpr ?_,fun x p => ?_⟩
  · intro m
    have r : Region M (fun x => stage E n m (addBits x z)) :=
      fun a => stageR _ _ _ (addD a (RV.const _))
    have sub : charge B n m ≤ charge E n m :=
      ll (size_mono (stageR B n m) r m
        (fun x ⟨w,l,t,c⟩ => stage_mono l _ ((b _ _).mp t x c)))
        (size_translate_le (stageR E n m) m z)
    exact ll (stretch_mono _ sub) ((bound_iff _ _).mp e m)
  · obtain ⟨m,t⟩ := (covered _ _ _).mp (d _ p)
    refine ⟨Cyl x m,(b _ _).mpr ?_,own _ _⟩
    intro y hy
    rw [Cyl,lo_tab]
    exact stageL _ _ _ _ _ (add_move (agreeCyl hy) (fun _ _ => rfl)) t

end IU221FO
