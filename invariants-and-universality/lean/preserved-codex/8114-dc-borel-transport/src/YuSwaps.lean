import YuActions

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

variable {F : N M → Real M → Real M} {r s : Γ → Real M} {t n : N M} {u v : Real M}

variable {R : Real M → Real M → Prop}
theorem realIf {p : Γ → Prop} [DecidablePred p] (d : D A p) (x : RV A r) (y : RV A s) :
    RV A (fun z => if p z then r z else s z) := by
  unfold RV
  simp only [apply_ite Real.v]
  exact V.ite d x.v y.v

theorem TapeMap.choose [DecidablePred P] (b : Visible B P)
    (d : ∀ {Γ : Type u} {A : Ctx M Γ} {a : Γ → M.obj}, V A a → D A (fun z => P (a z)))
    (u : TapeMap B x) (v : TapeMap B y) :
    TapeMap B (fun z => if P z then x z else y z) := by
  refine ⟨fun a => realIf (d a) (u.defn a) (v.defn a),fun i => ?_⟩
  apply ((b.both (u.coord i)).either (b.neg.both (v.coord i))).congr
  intro z
  by_cases h : P z <;> simp [h]

def swapAt (F : N M → Real M → Real M) (i j k : N M) (x : Real M) :=
  if bit x k = 1 then
    if bit (F i x) k ≠ 1 ∧ F j (F i x) = x then F i x else x
  else
    if bit (F j x) k = 1 ∧ F i (F j x) = x then F j x else x

def swaps (F : N M → Real M → Real M) (w : N M) :=
  swapAt F (lo w) (lo (hi w)) (hi (hi w))

theorem swaps_fields (d : Fields F) : Fields (swaps F) := by
  intro Γ A i x n t
  let a := d n.lo t
  let b := d n.hi.lo t
  apply realIf ((bitD t n.hi.hi).eq (Num.const 1))
  · exact realIf (((bitD a n.hi.hi).eq (Num.const 1)).neg.and (equalD (d n.hi.lo a) t)) a t
  exact realIf (((bitD b n.hi.hi).eq (Num.const 1)).and (equalD (d n.lo b) t)) b t

theorem swaps_map (dc : DC M) (b : ∀ i, RealMap (F i)) (i j k : N M) :
    RealMap (swapAt F i j k) := by
  let u := input dc
  let a := u.comp dc (b i)
  let v := u.comp dc (b j)
  have m : TapeMap (cant M) (fun z => swapAt F i j k (view M z)) := by
    apply TapeMap.choose (u.coord k) (fun x => (bitD (u.defn x) (Num.const _)).eq (Num.const _))
    · apply TapeMap.choose ((a.coord k).neg.both ((a.comp dc (b j)).equal dc u)) _ a u
      exact fun x => ((bitD (a.defn x) (Num.const _)).eq (Num.const _)).neg.and
        (equalD ((a.comp dc (b j)).defn x) (u.defn x))
    apply TapeMap.choose ((v.coord k).both ((v.comp dc (b i)).equal dc u)) _ v u
    exact fun x => ((bitD (v.defn x) (Num.const _)).eq (Num.const _)).and
      (equalD ((v.comp dc (b i)).defn x) (u.defn x))
  simpa only [view_eq] using m.realMap

theorem swaps_reverse (F : N M → Real M → Real M) (i j k : N M) (x : Real M) :
    swapAt F i j k (swapAt F i j k x) = x := by
  by_cases b : bit x k = 1
  · by_cases q : bit (F i x) k ≠ 1 ∧ F j (F i x) = x
    · have a : swapAt F i j k x = F i x := by rw [swapAt,ite_eq_left b,ite_eq_left q]
      rw [a,swapAt,ite_eq_right q.1,q.2,ite_eq_left ⟨b,rfl⟩]
    have a : swapAt F i j k x = x := by rw [swapAt,ite_eq_left b,ite_eq_right q]
    rw [a,a]
  by_cases q : bit (F j x) k = 1 ∧ F i (F j x) = x
  · have a : swapAt F i j k x = F j x := by rw [swapAt,ite_eq_right b,ite_eq_left q]
    rw [a,swapAt,ite_eq_left q.1,q.2,ite_eq_left ⟨b,rfl⟩]
  have a : swapAt F i j k x = x := by rw [swapAt,ite_eq_right b,ite_eq_right q]
  rw [a,a]

theorem all_swaps (dc : DC M) (g : Generators R F) (s : ∀ x y, R x y → R y x) :
    Generators R (swaps F) ∧ ∀ i x, swaps F i (swaps F i x) = x := by
  refine ⟨⟨swaps_fields g.defn,fun _ => swaps_map dc g.borel _ _ _,?_,?_⟩,
    fun _ _ => swaps_reverse _ _ _ _ _⟩
  · intro i x
    unfold swaps swapAt
    split <;> split
    · exact g.edges _ _
    · exact .inl rfl
    · exact g.edges _ _
    · exact .inl rfl
  intro x y p
  obtain ⟨i,a⟩ := g.covers _ _ p
  obtain ⟨j,b⟩ := g.covers _ _ (s x y p)
  by_cases l : x = y
  · rw [← l] at a b ⊢
    exact ⟨cp i (cp j 0),by simp only [swaps,lo_cp,hi_cp,swapAt,a,b,ite_self]⟩
  have t : ∃ k, ¬(bit x k = 1 ↔ bit y k = 1) := by
    apply Classical.byContradiction
    exact fun h => l (Real.by_bit (fun k => (bit_eq _ _ _).mpr (not_not.mp fun z => h ⟨k,z⟩)))
  obtain ⟨k,u⟩ := t
  by_cases h : bit x k = 1
  · have q : bit y k ≠ 1 := fun v => u ⟨fun _ => v,fun _ => h⟩
    exact ⟨cp i (cp j k),by rw [swaps,lo_cp,hi_cp,lo_cp,hi_cp,swapAt,ite_eq_left h,a,b,ite_eq_left ⟨q,rfl⟩]⟩
  have q : bit y k = 1 := not_not.mp fun v => u ⟨fun w => (h w).elim,fun w => (v w).elim⟩
  exact ⟨cp j (cp i k),by rw [swaps,lo_cp,hi_cp,lo_cp,hi_cp,swapAt,ite_eq_right h,a,b,ite_eq_left ⟨q,rfl⟩]⟩

end IU8114.Transport
