import IU881FlipWords
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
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

def joinedName (n : N M) (z : Real M) := join (observes d z) (otherName d n z)

theorem otherNameV (n : N M) (v : RV A y) : RV A (fun t => otherName d n (y t)) :=
  observationV _ _ (orbitFlip_rv n v)

theorem joinedNameV (n : N M) (v : RV A y) : RV A (fun t => joinedName d n (y t)) :=
  (observationV _ _ v).join (otherNameV d n v)

theorem joined_word_borel (n w : N M) :
    BTest M (fun z => InCyl (joinedName d n z) w) := by
  obtain ⟨u,v,h⟩ := split_joined_word w
  have a := test_mem (observationCell_borel d.e u)
  have b := test_mem (flip_borel n (observationCell_borel d.e v))
  apply (a.conj b).of_iff
  intro z
  rw [joinedName,h,flip_mem,observationCell_mem,observationCell_mem,view_eq,view_eq,
    and_iff_right (show M.mem z.v (IU882.C M) from (M.power_spec _ _).mpr z.sub),
    and_iff_right (show M.mem (orbitFlip n z).v (IU882.C M) from (M.power_spec _ _).mpr (Real.sub _))]
  rfl

theorem joined_open_borel (n : N M) (C : Real M) (j : N M) :
    BTest M (fun z => OpenAt C j (joinedName d n z)) :=
  test_ex (J:=fun w z => Mark C j w ∧ InCyl (joinedName d n z) w)
    (fun i v => (markD (RV.const _) (Num.const _) i).and (inCylD (joinedNameV d n v) i))
    (fun w => (test_const M _).conj (joined_word_borel d n w))

def leastIndex (n j : N M) (z : Real M) :=
  Machine.Smallest (Tagged 0 (observes d z) (otherName d n z)) j

theorem least_index_code (n : N M) (q : Num A i) (v : RV A y) :
    D A (fun t => leastIndex d n (i t) (y t)) := by
  have a := observationV d.G d.B v
  have b := otherNameV d n v
  apply D.and (taggedD (Num.const 0) q a b)
  apply D.allN
  have j := Num.norm (V.last A)
  exact (j.lt q.up).imp (taggedD (Num.const 0) j a.up b.up).neg

/-- Translate the coded open stages on the interleaved pair directly
into the tape sigma algebra. Both quantifiers are over the model. -/
theorem least_index_borel (n j : N M) : BTest M (leastIndex d n j) := by
  obtain ⟨C,c⟩ := open_index_bank (0 : N M)
  let P := fun b k z => OpenAt C (cp j (cp b k)) (joinedName d n z)
  have a (b) : BTest M (fun z => ∀ k, P b k z) :=
    test_all (J:=P b) (fun i v => openD (RV.const _) ((Num.const j).cp ((Num.const b).cp i))
      (joinedNameV d n v)) (fun _ => joined_open_borel d n C _)
  have v : tapeSequence M (fun b z => ∀ k, P b k z) := by
    intro Γ A i y u w
    apply D.allN
    exact openD (RV.const _) ((Num.const j).cp (u.up.cp (Num.norm (V.last A))))
      (joinedNameV d n w.up)
  apply (test_ex v a).of_iff
  intro z
  exact (exists_congr fun b => forall_congr' (c (observes d z) (otherName d n z) j b)).trans all_stages_iff

theorem least_core (n : N M) (z : Real M) (u : M.mem z.v (flipCore d n)) :
    ∃! j, leastIndex d n j z := by
  obtain ⟨i,h⟩ := (least_tagged 0 _ _).mp (flip_core_reductions d n z u).2
  exact ⟨i,h,fun _ k => Machine.Smallest.eq k h⟩

end IU881.Freeze
