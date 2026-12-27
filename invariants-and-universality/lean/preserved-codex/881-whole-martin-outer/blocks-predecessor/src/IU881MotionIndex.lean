import IU881MotionLaw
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

variable (T₁ : Motion l m)

def paired (x : Real M) := join (observes d x) (observes d (T₁.go x))

theorem pairedV (v : RV A y) : RV A (fun t => paired d T₁ (y t)) :=
  (observationV _ _ v).join (observationV _ _ (T₁.code v))

def leastProgram (j : N M) (x : Real M) :=
  Machine.Smallest (Tagged 0 (observes d x) (observes d (T₁.go x))) j

theorem leastD : tapeSequence M (leastProgram d T₁) := by
  intro Γ A i y u v
  have a := observationV d.G d.B v
  have b := observationV d.G d.B (T₁.code v)
  apply D.and (taggedD (Num.const 0) u a b)
  apply D.allN
  have j := Num.norm (V.last A)
  exact (j.lt u.up).imp (taggedD (Num.const 0) j a.up b.up).neg

theorem pair_word (w : N M) : BTest M (fun z => InCyl (paired d T₁ z) w) := by
  obtain ⟨u,v,h⟩ := split_joined_word w
  have a := test_mem (observationCell_borel d.e u)
  have b := test_mem (T₁.law d.m (observationCell_borel d.e v)).1
  apply (a.conj b).of_iff
  intro z
  rw [paired,h,T₁.mem,observationCell_mem,observationCell_mem,view_eq,view_eq,
    and_iff_right (show M.mem z.v (IU882.C M) from (M.power_spec _ _).mpr z.sub),
    and_iff_right (show M.mem (T₁.go z).v (IU882.C M) from (M.power_spec _ _).mpr (Real.sub _))]
  rfl

theorem least_test (j : N M) : BTest M (leastProgram d T₁ j) := by
  obtain ⟨C,c⟩ := open_index_bank (0 : N M)
  let P := fun b k z => OpenAt C (cp j (cp b k)) (paired d T₁ z)
  have o (i : N M) : BTest M (fun z => OpenAt C i (paired d T₁ z)) :=
    test_ex (J:=fun w z => Mark C i w ∧ InCyl (paired d T₁ z) w)
      (fun u v => (markD (RV.const _) (Num.const _) u).and (inCylD (pairedV d T₁ v) u))
      (fun w => (test_const M _).conj (pair_word d T₁ w))
  have a (b) : BTest M (fun z => ∀ k, P b k z) :=
    test_all (J:=P b) (fun i v => openD (RV.const _) ((Num.const j).cp ((Num.const b).cp i))
      (pairedV d T₁ v)) (fun _ => o _)
  have v : tapeSequence M (fun b z => ∀ k, P b k z) := by
    intro Γ A i y u w
    apply D.allN
    exact openD (RV.const _) ((Num.const j).cp (u.up.cp (Num.norm (V.last A))))
      (pairedV d T₁ w.up)
  apply (test_ex v a).of_iff
  intro z
  exact (exists_congr fun b => forall_congr' (c (observes d z) (observes d (T₁.go z)) j b)).trans
    all_stages_iff

def label (x : Real M) := pick 0 (fun j => leastProgram d T₁ j x)

theorem labelV (v : RV A y) : Num A (fun t => label d T₁ (y t)) :=
  Num.pick (r:=fun t j => leastProgram d T₁ j (y t))
    (leastD d T₁ (Num.norm (V.last A)) v.up)

theorem least_label {j : N M} {x : Real M} (u : leastProgram d T₁ j x) : label d T₁ x = j :=
  pick_spec (p:=fun i => leastProgram d T₁ i x) u (fun _ v => Machine.Smallest.eq v u)

theorem label_test (j : N M) : BTest M (fun x => label d T₁ x = j) := by
  have t := test_ex (leastD d T₁) (least_test d T₁)
  apply ((least_test d T₁ j).disj (t.neg.conj (test_const M (0 = j)))).of_iff
  intro x
  by_cases e : ∃ i, leastProgram d T₁ i x
  · obtain ⟨k,v⟩ := e
    rw [label, pick_spec (p:=fun i => leastProgram d T₁ i x) v (fun _ u => Machine.Smallest.eq u v)]
    exact ⟨fun h => Machine.Smallest.eq v (h.resolve_right fun h => h.1 ⟨k,v⟩),
      fun a => .inl (a ▸ v)⟩
  have h : label d T₁ x = 0 :=
    Eq.symm ((pick_iff _ _ _).mpr (.inr ⟨rfl,fun ⟨i,g,_⟩ => e ⟨i,g⟩⟩))
  rw [h]
  exact ⟨fun t => (t.resolve_left (fun g => e ⟨_,g⟩)).2,fun t => .inr ⟨e,t⟩⟩

def bank (j : N M) := tapeSet M (fun x => label d T₁ x = j)

theorem bankV (u : Num A i) : V A (fun t => bank d T₁ (i t)) :=
  vcut (V.const _) ((labelV d T₁ (RV.view (V.last _))).eq u.up)

theorem bank_labels : labelled (bank d T₁) (label d T₁) :=
  ⟨word_table (bankV d T₁ (Num.norm (V.root M))) (fun j => (label_test d T₁ j).borel),
    fun _ j => tapeSet_real (label_test d T₁ j).code _⟩

end IU881.Freeze.Block
