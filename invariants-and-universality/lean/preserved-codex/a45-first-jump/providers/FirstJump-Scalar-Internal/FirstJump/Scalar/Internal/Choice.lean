import FirstJump.Scalar.Internal.Null

/-! A single internal Borel choice on the input join r ⊕ X.
Each bit is the eventual bit of the least compatible output prefix. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Scalar.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal.Rounding RR.Internal.Energy RR.Internal.Cubical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable {Γ : Type u} {A : Ctx M Γ} {i j k l : Γ → N M}
variable {a b c d e f g h m n p q r s t x y z u₀ v₀ : N M}
variable {X Y Z R T W V U : Real M}


theorem separated_three (u : Earlier X Y) (v : Earlier Y Z) : Separated X Z := by
  obtain ⟨i,h⟩ := earlier_rank u
  obtain ⟨j,w⟩ := earlier_rank v
  exact ⟨i ⊞ j,llt (Sle.mpr (rank_persists h (leP i j))) (rank_persists w (leQ i j))⟩

theorem least_output (R T X : Real M) : ∃ Y, Least (Graph R T X) Y := by
  obtain ⟨Y,h⟩ := total_image R T X
  by_cases e : ∃ W, Graph R T X W ∧ Earlier W Y
  · obtain ⟨W,p,a⟩ := e
    exact ⟨W,p,fun Z q b => separated_ne (separation_reverse q h (separated_three b a)) rfl⟩
  exact ⟨Y,h,fun W p a => e ⟨W,p,a⟩⟩

def transform (r X : Real M) := Classical.choose (least_output (evenTape r) (oddTape r) X)

theorem transform_least (r X : Real M) : Least (Graph (evenTape r) (oddTape r) X) (transform r X) :=
  Classical.choose_spec (least_output _ _ _)

theorem transform_graph (r X : Real M) : Graph (evenTape r) (oddTape r) X (transform r X) :=
  (transform_least _ _).1

theorem stabilize (h : Least (Graph R T X) Y) (i : N M) :
    ∃ n, ∀ m, n ≤ m → ∀ W, Cell R T X W m → rank Y i ≤ rank W i := by
  let P := fun n W => i ≤ n ∧ (Cell R T X W n → rank Y i ≤ rank W i)
  have d : ChoiceDef M P := fun n w =>
    ((Num.const _).le n).and ((cellD (RV.const _) (RV.const _) (RV.const _) w n).imp
      ((Num.const _).le (rankD w (Num.const _))))
  have l (n) : Local n (P n) := by
    intro W V a u
    refine ⟨u.1,fun v => ?_⟩
    rw [← rank_agree (a.mono u.1)]
    exact u.2 (by unfold Cell;rw [rank_agree a];exact v)
  have g (n m : N M) (a : n ≤ m) (W : Real M) : P n W → P m W :=
    fun p => ⟨ll p.1 a,fun b => p.2 (cell_mono a b)⟩
  have e (W : Real M) : ∃ n, P n W := by
    by_cases t : Graph R T X W
    · exact ⟨i,refl _,fun _ => (total _ _).resolve_right (fun z => h.2 W t (earlier_of_rank z))⟩
    obtain ⟨n,u⟩ := Classical.not_forall.mp t
    exact ⟨i ⊞ n,leP _ _,fun z => (u (cell_mono (leQ _ _) z)).elim⟩
  obtain ⟨n,w⟩ := RR.Internal.bounded_stage d l g e
  exact ⟨n,fun m a W => (g _ _ a W (w W)).2⟩

def ReadsBit (R T X : Real M) (i n : N M) :=
  ∃ Y, Cell R T X Y n ∧ bit Y i = 1 ∧ ∀ W, Cell R T X W n → rank Y (S i) ≤ rank W (S i)

theorem readsBitD {r t x : Γ → Real M} (a : RV A r) (b : RV A t) (c : RV A x)
    (u : Num A i) (v : Num A j) : D A (fun z => ReadsBit (r z) (t z) (x z) (i z) (j z)) := by
  apply D.exR
  let y := RV.view (V.last A)
  apply D.and (cellD a.up b.up c.up y v.up)
  apply D.and ((bitD y u.up).eq (Num.const _))
  apply allR
  let w := RV.view (V.last A.up)
  exact (cellD a.up.up b.up.up c.up.up w v.up.up).imp
    ((rankD y.up u.s.up.up).le (rankD w u.s.up.up))

theorem eventual_bit (h : Least (Graph R T X) Y) (i : N M) :
    bit Y i = 1 ↔ ∃ j, ∀ k, ReadsBit R T X i (j ⊞ k) := by
  obtain ⟨n,a⟩ := stabilize h (S i)
  constructor
  · exact fun u => ⟨n,fun k => ⟨Y,h.1 _,u,a _ (leP _ _)⟩⟩
  rintro ⟨j,u⟩
  obtain ⟨W,v,w,t⟩ := u n
  have e := anti (a _ (leQ _ _) _ v) (t Y (h.1 _))
  exact (step_rank_inj e).2.trans w

def Query (J : Real M) (i n : N M) :=
  ReadsBit (evenTape (evenTape J)) (oddTape (evenTape J)) (oddTape J) i n

theorem query_local (a : Agree X Y (ev (ev n))) (j : N M) : Query X j n ↔ Query Y j n := by
  obtain ⟨b,c⟩ := pair_agreement a
  obtain ⟨d,e⟩ := pair_agreement b
  unfold Query ReadsBit Cell
  rw [rank_agree d,rank_agree e,rank_agree (c.mono (leP _ _))]

theorem query_code (M : Model.{u}) : ∃ C : Real M, ∀ J i j k,
    OpenAt C (cp i (cp j k)) J ↔ Query J i (j ⊞ k) := by
  let z := Num.norm (V.root M)
  let a := z.lo.hi.lo.add z.lo.hi.hi
  let b := sampleD z.hi
  obtain ⟨C,h⟩ := mark_set (M:=M) (fun v w =>
    lo w = ev (ev (lo (hi v) ⊞ hi (hi v))) ∧ Query (sample w) (lo v) (lo (hi v) ⊞ hi (hi v)))
    ((z.hi.lo.eq ((a.add a).add (a.add a))).and
      (readsBitD (evenD (evenD b)) (oddD (evenD b)) (oddD b) z.lo.lo a))
  refine ⟨C,fun J i j k => ?_⟩
  simp only [OpenAt,h,lo_cp,hi_cp]
  constructor
  · rintro ⟨w,⟨e,u⟩,v⟩
    exact (query_local (by rw [← e];exact (sample_mem w).same v : Agree (sample w) J
      (ev (ev (j ⊞ k)))) i).mp u
  intro u
  exact ⟨Cyl J (ev (ev (j ⊞ k))),⟨lo_tab _ _,(query_local
    (agreeCyl (sample_mem (Cyl J (ev (ev (j ⊞ k)))))) i).mp u⟩,own _ _⟩

theorem transform_borel (M : Model.{u}) :
    ∃ G : M.obj, ∃ C : Real M, Borel G C ∧ ∀ r X Y,
      Rel G (join r X) Y ↔ transform r X = Y := by
  obtain ⟨C,w⟩ := query_code M
  obtain ⟨G,b⟩ := graph_of_code C
  refine ⟨G,C,b,fun r X Y => ?_⟩
  have h : Reads C (join r X) (transform r X) := by
    intro i
    simp only [w,Query,(unpair _ _).1,(unpair _ _).2]
    exact eventual_bit (transform_least _ _) _
  rw [read_rel b.1]
  exact ⟨reads_unique h,fun e => e ▸ h⟩

end FirstJump.Scalar.Internal
