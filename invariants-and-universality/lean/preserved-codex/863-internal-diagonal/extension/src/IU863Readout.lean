import IU863Kraft
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 4200
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}


namespace Readout

def Cert (H : M.obj) (j i w : N M) :=
  ∀ a : Real M, InCyl a w → OpenAt (entry M H j) i a

def Index (H : M.obj) (T : Real M) :=
  ∀ j i w, Mark T (cp j i) w ↔ Cert H j i w

theorem index_exists (M : Model.{u}) (H : M.obj) : ∃ T, Index (M:=M) H T := by
  obtain ⟨T,e⟩ := mark_set (fun u w : N M => Cert H (lo u) (hi u) w) (by
    apply D.allR
    let r := RV.view (V.last (base M))
    let n := (Num.norm (V.root M)).up
    exact (inCylD r n.hi).imp (openD (entryD (V.const _) n.lo.lo) n.lo.hi r))
  exact ⟨T,fun j i w => by rw [e,lo_cp,hi_cp]⟩

def Access (T a : Real M) (j i n : N M) := bit T (cp (cp j i) (Cyl a n))

variable {H : M.obj} {T a s y : Real M} {j i n : N M}
theorem access_sound (e : Index H T) (h : Access T a j i n = 1) :
    OpenAt (entry M H j) i a :=
  (e j i _).mp (bit_one.mp h) a (own a n)

theorem access_complete (e : Index H T) (h : OpenAt (entry M H j) i a) :
    ∃ n, Access T a j i n = 1 := by
  obtain ⟨w,hm,hw⟩ := h
  refine ⟨lo w,bit_one.mpr ((e j i _).mpr (fun b hb => ?_))⟩
  exact ⟨w,hm,hw.transfer (agreeCyl hb)⟩

theorem access_comp (T a : Real M) (j : N M) {f g : Fn M}
    (u : Computes (bit (join T a)) f) (v : Computes (bit (join T a)) g) :
    Computes (bit (join T a)) (fun p => Access T a j (f p) (g p)) := by
  have t : Computes (bit (join T a)) (bit T) := join_l _ _
  have r : Computes (bit (join T a)) (bit a) := join_r _ _
  exact t.ap (((Computes.kon j).pair u).pair (v.tab (r:=fun _ => bit a)
    (r.ap Computes.ident.right)))

def Signals (s y : Real M) :=
  ∀ i, (bit y (ev i) = 1 ↔ bit s i = 1) ∧ (bit y (S (ev i)) = 1 ↔ bit s i = 0)

theorem signals_exists (s : Real M) : ∃ y, Signals s y := by
  let b : Fn M := fun i => if bit s i = 0 then 1 else 0
  have v : Inside b := (Computes.ifz (Computes.self (bitIn s))
    (Computes.kon _) (Computes.kon _)).1
  refine ⟨join s (tape b),fun i => ?_⟩
  unfold ev
  rw [(join_spec _ _ i).1,(join_spec _ _ i).2,v.bit_tape]
  unfold b
  by_cases h : bit s i = 0 <;> simp [h,Ne.symm nz]

theorem signalsD {x y : Γ → Real M} (a : RV A x) (b : RV A y) :
    D A (fun z => Signals (x z) (y z)) := by
  apply D.allN
  let n := Num.norm (V.last A)
  exact (((bitD b.up (n.add n)).eq (Num.const _)).iff
    ((bitD a.up n).eq (Num.const _))).and
    (((bitD b.up (n.add n).s).eq (Num.const _)).iff ((bitD a.up n).eq (Num.const _)))

def searchTest (T a : Real M) (j p : N M) : N M :=
  if Access T a j (ev (lo p)) (hi p) = 0 then
    (if Access T a j (S (ev (lo p))) (hi p) = 0 then 1 else 0)
  else 0

theorem test_comp (T a : Real M) (j : N M) :
    Computes (bit (join T a)) (searchTest T a j) := by
  let d := Computes.ident (o:=bit (join T a))
  let u := d.left.add d.left
  exact (access_comp T a j u d.right).ifz
    ((access_comp T a j u.succ d.right).ifz (.kon _) (.kon _)) (.kon _)

theorem bit_cases (s : Real M) (i : N M) : bit s i = 0 ∨ bit s i = 1 := by
  unfold bit; split <;> simp

theorem hit_iff (T a : Real M) (j i n : N M) :
    searchTest T a j (cp i n) = 0 ↔
    Access T a j (ev i) n = 1 ∨ Access T a j (S (ev i)) n = 1 := by
  have dich (h : N M) : Access T a j h n = 0 ∨ Access T a j h n = 1 :=
    bit_cases _ _
  rcases dich (ev i) with d|d <;> rcases dich (S (ev i)) with e|e <;>
    simp only [searchTest,lo_cp,hi_cp,d,e,ite_true,nz,Ne.symm nz] <;> simp

theorem compute_piece (e : Index H T) (u : Signals s y)
    (d : ∀ i, bit y i = 1 ↔ OpenAt (entry M H j) i a) : TLe s (join T a) := by
  have t := test_comp T a j
  have totalHit (i : N M) : ∃ n, searchTest T a j (cp i n) = 0 := by
    rcases bit_cases s i with h|h
    · obtain ⟨n,v⟩ := access_complete e ((d _).mp ((u i).2.mpr h))
      exact ⟨n,(hit_iff _ _ _ _ _).mpr (.inr v)⟩
    · obtain ⟨n,v⟩ := access_complete e ((d _).mp ((u i).1.mpr h))
      exact ⟨n,(hit_iff _ _ _ _ _).mpr (.inl v)⟩
  have least (i : N M) :=
    Machine.least (P:=fun n => searchTest T a j (cp i n) = 0)
      (((FnV.fixed t.1).call ((Num.const i).cp (Num.norm (V.root M)))).eq (Num.const _))
      (totalHit i)
  let b := fun i => (least i).choose
  have hb : Computes (bit (join T a)) b :=
    t.search (fun i => (least i).choose_spec)
  have r := access_comp T a j (Computes.ident.add Computes.ident) hb
  apply r.cong
  intro i
  change Access T a j (ev i) (b i) = bit s i
  by_cases v : Access T a j (ev i) (b i) = 1
  · exact v.trans ((u _).1.mp ((d _).mpr (access_sound e v))).symm
  have l := ((hit_iff T a j i (b i)).mp (least i).choose_spec.1).resolve_left v
  have z : Access T a j (ev i) (b i) = 0 := (bit_cases _ _).resolve_right v
  exact z.trans ((u _).2.mp ((d _).mpr (access_sound e l))).symm

end Readout

end IU863
end
