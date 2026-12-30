import FirstJump.Prescribed.Generic
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Prescribed.Internal
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {o a c : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {P Q : N M → Prop}

open IU8114.Finite
variable {d f : Fn M}

theorem local_join (l : Agree x y n) (b : Real M) : Agree (join b x) (join b y) n := by
  intro i hi
  rcases parity i with ⟨j,rfl|rfl⟩
  · exact (join_spec b x j).1.trans (join_spec b y j).1.symm
  exact (join_spec b x j).2.trans
    ((l j (llt (leP _ _) (trans (next _) hi))).trans (join_spec b y j).2.symm)

theorem joinPC (h : Computes (bit b) a) (l : Computes (bit b) c) :
    Computes (bit b) (fun i => bit (join b (sample (a i))) (c i)) := by
  have d := (compDiv (bit b)).ap l
  apply (d.right.ifz ((Computes.self (bitIn b)).ap d.left) (samplePC h d.left)).cong
  intro i
  rcases parity (c i) with ⟨j,e|e⟩
  · simp only [e,div_even,lo_cp,hi_cp,ite_true]; exact (join_spec _ _ j).1.symm
  simp only [e,div_odd,lo_cp,hi_cp,ite_eq_right nz]; exact (join_spec _ _ j).2.symm

theorem variesPC (h : Computes (bit b) a) (l : Computes (bit b) c) (z : Computes (bit b) d)
    (r : Computes (bit b) f) {v : Fn M} (u : Computes (bit b) v) :
    Check (bit b) (fun i => Rule (join b (sample (a i))) (c i) (d i) (f i) (v i)) := by
  apply (selectPC (Check.eq z.left (kon 0)) (Check.eq u (joinPC h r)) (rulePC l z r u)).congr
  intro i
  by_cases e : lo (d i) = 0 <;> simp only [Rule,e,ite_true,ite_false]

theorem verified_joinPC (h : Computes (bit b) a) (l : Computes (bit b) c) :
    Check (bit b) (fun i => Verified (join b (sample (a i))) (c i)) := by
  apply Check.congr (P:=fun z => ∀ e, e < lo (c z) → ∀ i, i < lo (c z) →
    ∀ y, y < lo (c z) → Row (c z) e i y → Rule (join b (sample (a z))) (c z) e i y)
  · apply checkEvery _ l.left
    apply checkEvery _ (l.ap ident.left).left
    apply checkEvery _ (l.ap ident.left.left).left
    have v := l.ap ident.left.left.left
    exact impliesPC (rowPC v ident.left.left.right ident.left.right ident.right)
      (variesPC (h.ap ident.left.left.left) v ident.left.left.right ident.left.right ident.right)
  exact fun _ => ⟨fun h e i y p => h e (range_row p).1 i (range_row p).2.1 y
    (range_row p).2.2 p,fun h e _ i _ y _ => h e i y⟩

theorem transfer (h : Verified x t) (l : Agree x y (lo t)) : Verified y t := by
  intro e i j a
  have u := h e i j a
  have b := l i (range_row a).2.1
  unfold Rule at u ⊢
  rwa [← b]

def question (b : Real M) (i : N M) :=
  lo (lo (hi (hi i))) ≤ lo (lo (hi i)) ∧
  HaltCert (join b (sample (lo (hi i)))) (lo i) (hi (hi i))

theorem questionPC (b : Real M) : Check (bit b) (question b) :=
  (Check.le ident.right.right.left.left ident.right.left.left).both
    ((verified_joinPC ident.right.left ident.right.right.left).both
    (rowPC ident.right.right.left ident.left.left
      (ident.left.right.pair ident.right.right.right) (kon 0)))

theorem question_spec (b g : Real M) (i : N M) :
    Meets (instanceAt (question b) i) g ↔ Halts (join b g) i := by
  constructor
  · rintro ⟨w,t,u,h⟩
    simp only [instanceAt,question,lo_cp,hi_cp] at h
    exact ⟨t,transfer h.2.1 (local_join (((sample_mem w).same u).mono h.1) b),h.2.2⟩
  rintro ⟨t,u,h⟩
  refine ⟨Cyl g (lo (lo t)),t,own g _,?_⟩
  simp only [instanceAt,question,lo_cp,hi_cp,Cyl,lo_tab]
  exact ⟨refl _,transfer u (local_join (agreeCyl (sample_mem _)) b),h⟩

theorem generic_jump (h : Generic b g) :
    TLe (jump (join b g)) (join (jump b) g) := by
  apply read_tape
  exact (decision (questionPC b) h).congr fun i =>
    (question_spec b g i).trans (jump_spec _ i).symm

end FirstJump.Prescribed.Internal
