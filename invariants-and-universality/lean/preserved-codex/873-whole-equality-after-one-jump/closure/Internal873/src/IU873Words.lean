import IU873Target
import J821Paste
/-! The two finite alphabets are bijective at every internal length. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}

theorem nat_sub (n : N M) : M.sub n.v M.omega := by
  apply D.ind (r:=fun n => M.sub n.v M.omega) _ _ _ n
  · exact dsub (Num.norm (V.root M)) (V.const _)
  · exact fun x p => (M.empty_spec x p).elim
  intro i h x hx
  rcases (M.union_spec _ _).mp hx with ⟨y,t,u⟩
  rcases (M.pair_spec _ _ _).mp t with rfl|rfl
  · exact h _ u
  · have e : x = i.v := ((M.pair_spec _ _ _).mp u).elim id id
    exact e.symm ▸ i.ok

def seg (a : Real M) (n : N M) := cut M n.v fun j => M.mem j a.v

theorem segD (v : RV A x) (b : Num A i) : V A (fun t => seg (x t) (i t)) :=
  vcut b ((V.last _).mem v.up.v)

theorem seg_spec (a : Real M) (n : N M) (j : M.obj) :
    M.mem j (seg a n) ↔ M.mem j n.v ∧ M.mem j a.v :=
  mem_cut _ ((V.root M).mem (V.const _)) _

theorem seg_sub (a : Real M) (n : N M) : M.sub (seg a n) n.v :=
  fun _ t => ((seg_spec _ _ _).mp t).1

theorem seg_iff {a b : Real M} {n : N M} : seg a n = seg b n ↔ Agree a b n := by
  constructor
  · intro h j l
    have e : M.mem j.v a.v ↔ M.mem j.v b.v := by
      have u := (seg_spec a n j.v).trans (and_iff_right (show M.mem j.v n.v from l))
      rw [h,seg_spec,and_iff_right (show M.mem j.v n.v from l)] at u
      exact u.symm
    simp only [bit,e]
  · intro h
    apply M.ext
    intro j
    rw [seg_spec,seg_spec]
    apply and_congr_right
    intro t
    let k : N M := ⟨j,nat_sub n _ t⟩
    exact bit_one.symm.trans ((iff_of_eq (congrArg (· = (1 : N M)) (h k t))).trans bit_one)

theorem seg_view {s : M.obj} {n : N M} (h : M.sub s n.v) : seg (view M s) n = s := by
  let a : Real M := ⟨s,fun _ t => nat_sub n _ (h _ t)⟩
  rw [show view M s = a from view_eq a]
  exact M.ext _ _ fun j => (seg_spec _ _ _).trans ⟨And.right,fun v => ⟨h _ v,v⟩⟩

theorem extends_iff (a : Real M) (s : M.obj) (n : N M) :
    extendsWord M a.v s n ↔ s = seg a n := by
  constructor
  · rintro ⟨d,e⟩
    exact M.ext _ _ fun j => Iff.trans
      ⟨fun h => ⟨d _ h,(e _ (d _ h)).mpr h⟩,fun ⟨u,v⟩ => (e _ u).mp v⟩
      (seg_spec _ _ _).symm
  · rintro rfl
    exact ⟨seg_sub _ _,fun j l => ((seg_spec _ _ _).trans (and_iff_right l)).symm⟩

theorem cyl_same {a b : Real M} {n : N M} : Cyl a n = Cyl b n ↔ Agree a b n := by
  refine ⟨fun h => agreeCyl ?_,cyl_eq⟩
  rw [h]; exact own _ _

theorem cyl_unword {w n : N M} (h : Level n w) : Cyl (unword w) n = w := by
  obtain ⟨a,rfl⟩ := h
  exact (cyl_eq (agreeCyl (unword_cyl _))).symm

theorem seg_unword_inj {w t n : N M} (h : Level n w) (g : Level n t)
    (e : seg (unword w) n = seg (unword t) n) : w = t :=
  (cyl_unword h).symm.trans ((cyl_eq (seg_iff.mp e)).trans (cyl_unword g))

theorem hit_mono {O : M.obj} {n m : N M} {a b : Real M} (l : n ≤ m) (d : Agree a b m)
    (h : hit M O a.v n) : hit M O b.v n := by
  obtain ⟨s,t,u⟩ := h
  exact ⟨s,t,(extends_iff _ _ _).mpr (((extends_iff _ _ _).mp u).trans
    (seg_iff.mpr (d.mono l)))⟩

theorem seen_seg (O : M.obj) (n : N M) (a : Real M) :
    seen M O (seg a n) n ↔ ∃ j, j ≤ n ∧ hit M O a.v j := by
  have eq : ∀ j, j ≤ n → (hit M O (seg a n) j ↔ hit M O a.v j) := by
    intro j l
    unfold hit extendsWord
    apply exists_congr
    intro w
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    exact forall_congr' fun v => forall_congr' fun h => by
      have t : M.mem v n.v := tll (a:=⟨v,nat_sub j _ h⟩) h l
      rw [seg_spec,and_iff_right t]
  exact (and_iff_right (seg_sub _ _)).trans (exists_congr fun j => and_congr_right (eq j))

end IU873
