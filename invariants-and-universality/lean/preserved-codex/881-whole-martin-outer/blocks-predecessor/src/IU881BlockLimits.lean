import IU881BlockNull
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

variable {J : N M → M.obj} {label : Real M → N M}

def labelled (J : N M → M.obj) (label : Real M → N M) :=
  wordTable M (ActualBorel M) J ∧ ∀ x : Real M, ∀ j, M.mem x.v (J j) ↔ label x = j

theorem post_disjoint (ad : AD M) (w : labelled J label) {i j : N M} (h : i ≠ j)
    (a : N M) (z : Real M) (p : prefixWeight d a z ≠ M.empty) :
    M.sub (CutAdd M (post d (J i) i a z) (post d (J j) j a z)) (CutOne M) := by
  have e := entry w.1 i
  have f := entry w.1 j
  have g := marked_borel a e
  have v := marked_borel a f
  have r := section_probability d (kernel_at_data d ad) z
  have b := prefix_unit d ad a
  apply mass_cancel (b.r.cut z) p (b.b z) (cutAdd_mem ((post_unit d ad e i a).r.cut z)
    ((post_unit d ad f j a).r.cut z)) (cutOne_mem M) (subId _)
  rw [cut_left_distrib (b.r.cut z) ((post_unit d ad e i a).r.cut z)
    ((post_unit d ad f j a).r.cut z),post_product d ad e,post_product d ad f,cut_mul_one (b.r.cut z)]
  have t : ∀ x, ¬ (M.mem x (marked M a (J i)) ∧ M.mem x (marked M a (J j))) := by
    intro x u
    obtain ⟨y,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp g).1 _ u.1)
    exact h (((w.2 y i).mp ((tapeMeet_spec _ _ _).mp u.1).2).symm.trans
      ((w.2 y j).mp ((tapeMeet_spec _ _ _).mp u.2).2))
  unfold mass kernelSection
  rw [← probability_add_two r g v t]
  apply probability_mono r (borel_union_two g v) (prefix_borel a)
  intro t' u
  rcases (tapeUnion_spec _ _ _).mp u with y|y <;> exact ((tapeMeet_spec _ _ _).mp y).1

theorem common (ad : AD M) (w : wordTable M (ActualBorel M) J) (x : Real M)
    (u : M.mem x.v (core d J l m)) :
    M.mem (observes d x).v (kernelNames d) ∧
    (∀ k, prefixWeight d (Cyl x k) (observes d x) ≠ M.empty) ∧
    (∀ j, CutSummable M (fun i => charged d (J j) j l m i x)) ∧
    ∀ j, M.mem x.v (J j) → ∀ q, cutHas (CutOne M) q →
      ∃ i, ∀ k, i ≤ k → cutHas (reading d (J j) j l m k x) q := by
  simp only [core,tapeMeet_spec,clopenDiff_spec] at u
  obtain ⟨⟨g,h⟩,⟨_,a⟩,_,b⟩ := u
  have y := ((pull_mem _ _ _ _).mp g).2
  rw [view_eq] at y
  refine ⟨y,fun k => ?_,fun j => energy_finite d ad (entry w j) j l m x (fun v => b
    ((tapeSet_real (tape_ex (F:=overflow d J l m) (overflow_sequence d w l m)) x).mpr ⟨j,v⟩)),
    fun j t q r => ?_⟩
  · change M.mem (observes d x).v (kernelNames d) at y
    rw [prefix_on_names d ad y (k:=k) ⟨x,rfl⟩]
    apply (good_history d (data_readback d ad) h).2
    rw [inputCell_spec,view_eq]
    exact ⟨(M.power_spec _ _).mpr x.sub,own _ _⟩
  apply Classical.byContradiction
  intro p
  apply a
  refine (tapeSet_real (tape_ex (F:=missFamily d J l m) (miss_sequence d w l m)) x).mpr
    ⟨j,cp q.num q.den,?_⟩
  change missed d (J j) j l m (qRead M (qCode q)) x
  rw [qRead_code]
  exact ⟨t,r,fun i => Classical.byContradiction fun c => p ⟨i,fun k v =>
    Classical.byContradiction fun g' => c ⟨k,v,g'⟩⟩⟩

theorem converges (ad : AD M) (w : labelled J label) (x : Real M)
    (u : M.mem x.v (core d J l m)) (j : N M) :
    tendsToCut M (fun i => reading d (J j) j l m i x)
      (if label x = j then CutOne M else M.empty) := by
  obtain ⟨_,b,_,v⟩ := common d ad w.1 x u
  have t (j k) := reading_unit d ad (entry w.1 j) j l m k
  split
  · rename_i h
    exact ⟨v j ((w.2 x j).mpr h),fun _ _ s r => ⟨0,fun k _ g =>
      r (numerical_cut_down (cutOne_mem M) ((t j k).b x _ g) s)⟩⟩
  rename_i h
  refine ⟨fun _ s => (M.empty_spec _ s).elim,fun _ r _ _ => ?_⟩
  exact other_vanish (s:=fun k => reading d (J (label x)) (label x) l m k x)
    (fun k => (t _ k).r.cut x) (fun k => (t j k).r.cut x)
    (fun k => post_disjoint d ad w h _ _ (b (start l m k)))
    (v _ ((w.2 x _).mpr rfl)) r

end IU881.Freeze.Block
