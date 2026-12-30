import FirstJump.Internal.Shifted.Programs
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open RR.Internal.Chart RR.Internal.Consumer Computes
variable {B b X Y r s t a c m : Real M} {n v k₀ : N M}


open Reading
variable {F : Real M → M.obj}
variable {p q : Γ → Real M}

def Row (b B m r : Real M) (i : N M) (s : Real M) :=
  Regular B s ∧ TwoTests (join r s) (join (present b B s) m) m i

def ConditionP (b B m t r : Real M) (d : N M) :=
  Regular B t ∧ MartinLof (present b B t) m ∧ NearFull (Row b B m r (lo d)) (hi d)

theorem rowChoice (b B m r : Real M) : ChoiceDef M (Row b B m r) :=
  fun i s => (regularD B s).and
    (testsD ((RV.const r).join s) ((presentD b B s).join (RV.const m)) (RV.const _) i)

theorem condition_p (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (u : OnCone (Raises F)) (c : Cofinal (Source F)) :
    OnCone (fun b => ∀ B, Coordinates B → ∃ m, Common b B m ∧
      AE (fun t => ∀ r, F (present b B t) = degree r → ∃ d, ConditionP b B m t r d)) := by
  obtain ⟨z,g⟩ := shifted_minimum ad dc f u
  obtain ⟨a,h⟩ := source_cone ad f c
  refine ⟨join z a,fun b v B y => ?_⟩
  obtain ⟨m,p,e⟩ := g b ((join_l _ _).trans v) B y
  refine ⟨m,p,e.mono ?_⟩
  intro t w r l
  have j : AE (fun s => ∃ i, Row b B m r i s) := by
    apply w.2.mono
    intro s q
    obtain ⟨x,d⟩ := f.2.1 (present b B s)
    obtain ⟨i,k⟩ := h (present b B s)
      ((join_r _ _).trans (v.trans (join_l _ _))) m x q.1.2 d
    have o := (degree_eq _ _).mp (q.2 r x l d)
    obtain ⟨i₁,z₁⟩ := k.transport ((join_l _ _).trans o.2) (TLe.refl _)
    exact ⟨i₁,q.1.1,z₁⟩
  obtain ⟨i,k,o⟩ := choose_program ad (rowChoice b B m r) j
  exact ⟨cp i k,w.1.1,w.1.2.1,by rw [lo_cp,hi_cp];exact o⟩

theorem seesVarD (b : RV A x) (u : Num A i) (t : N M) (v : RV A y) (w : Num A j) :
    D A (fun z => Sees (x z) (i z) t (y z) (j z)) := by
  have f := (FnV.fixed (askPC (M:=M) ident.left (kon t) ident.right.left ident.right.right).1).call
    (u.cp ((cylD v w).cp w))
  apply D.congr ((bitD b f).eq (Num.const 1))
  intro z
  simp only [lo_cp,hi_cp,Sees,ask,path_local (agreeCyl (sample_mem (Cyl (y z) (j z))))]

theorem namesVarD (p : RV A x) (u : RV A y) :
    D A (fun z => Names (x z) (y z)) := by
  apply D.exR
  apply D.exR
  let r := (RV.view (V.last A)).up
  let a := RV.view (V.last A.up)
  apply D.and (Representation.eqD u.up.up (r.join a))
  apply D.allN
  apply D.allN
  let i := (Num.norm (V.last A.up.up)).up
  let n := Num.norm (V.last A.up.up.up)
  exact ((seesVarD p.up.up.up.up i 0 r.up.up n).imp ((bitD a.up.up i).eq (Num.const _))).and
    ((seesVarD p.up.up.up.up i 1 r.up.up n).imp ((bitD a.up.up i).eq (Num.const _)))

theorem KvarD (b : RV A x) (p : RV A y) (m : RV A z) :
    D A (fun t => K (x t) (Names (y t)) (z t)) := by
  apply D.exR
  let c := RV.view (V.last A)
  exact (namesVarD p.up c).and (openD (Joint.testD (b.up.join c)) (Num.const _) m.up).neg

theorem regularVarD (p : RV A x) (q : RV A y) :
    D A (fun z => Regular (x z) (y z)) := by
  apply D.allN
  let i := (Num.norm (V.last A)).up
  let n := Num.norm (V.last A.up)
  exact (D.exN (seesVarD p.up.up i 0 q.up.up n)).or (D.exN (seesVarD p.up.up i 1 q.up.up n))

theorem presentVarD (b : RV A x) (p : RV A y) (v : RV A z) :
    RV A (fun t => present (x t) (y t) (z t)) := by
  apply b.join
  apply v.join
  apply FnV.tape
  apply Num.cond _ (Num.const _) (Num.const _)
  apply D.exN
  exact seesVarD p.up.up (Num.norm (V.last A)).up 1 v.up.up (Num.norm (V.last A.up))

theorem rowD (a : RV A x) (b : RV A y) (c : RV A z) (r : RV A p) (n : Num A i) (s : RV A q) :
    D A (fun t => Row (x t) (y t) (z t) (p t) (i t) (q t)) :=
  (regularVarD b s).and (testsD (r.join s) ((presentVarD a b s).join c) c n)

theorem stage_countD (u : RV A x) (w : Num A i) (n : Num A j) :
    Num A (fun t => amt (stage (x t) 0 (j t)) (sample (i t)) (lo (i t)) (j t)) := by
  apply countD (P:=fun t => slice (onBlock (stage (x t) 0 (j t)) (sample (i t)) (lo (i t))) (j t))
  apply D.exR
  let z := (Num.norm (V.last A)).up
  let v := RV.view (V.last A.up)
  exact (z.eq (cylD v n.up.up)).and ((agreeD (sampleD w.up.up) v w.lo.up.up).and
    (stageD u.up.up (Num.const _) n.up.up v))

theorem nearFullD {P : Γ → Real M → Prop} (w : Num A i)
    (d : D A.up.up.up (fun z => P z.1.1.1 (view M z.2))) :
    D A (fun t => NearFull (P t) (i t)) := by
  unfold NearFull
  apply D.exR
  apply D.exN
  let U := (RV.view (V.last A)).up.up
  let k := (Num.norm (V.last A.up)).up
  let a := w.up.up.up
  apply D.and
  · apply allR
    let r := RV.view (V.last A.up.up)
    exact (agreeD (sampleD a) r a.lo).imp ((openD U (Num.const _) r).neg.imp d)
  apply D.allN
  let n := Num.norm (V.last A.up.up)
  have z := amtD (univR M) (sampleD a) a.lo n
  exact (a.lo.le n).imp (((stretchD (Listing.Lottery.timesD (Num.const (hundred M))
    (stage_countD U a n)) k).add z).le (stretchD z k))

theorem conditionD (a : RV A x) (b : RV A y) (c : RV A z) (t : RV A p) (r : RV A q)
    (n : Num A i) : D A (fun l => ConditionP (x l) (y l) (z l) (p l) (q l) (i l)) := by
  apply D.and (regularVarD b t)
  apply D.and (mlD (presentVarD a b t) c)
  exact nearFullD (P:=fun l => Row (x l) (y l) (z l) (q l) (lo (i l))) n.hi
    (rowD a.up.up.up b.up.up.up c.up.up.up r.up.up.up n.lo.up.up.up (RV.view (V.last _)))

end FirstJump.Internal.Shifted
