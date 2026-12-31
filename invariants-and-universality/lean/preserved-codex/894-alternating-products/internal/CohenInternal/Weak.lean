import CohenInternal.Failure
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R V Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

theorem last_op (M : Model.{u}) :
    ∃ q, ∀ B R : Real M, run q (graph (join B R)) = graph R := by
  obtain ⟨d,k⟩ := realize (test_bit (M:=M) ((ident.left.add ident.left).succ.pair ident.right))
  refine ⟨d,fun B R => Real.by_mem fun i => ?_⟩
  rw [← bit_one,← bit_one,k,graph_pair,graph_spec,(join_spec B R _).2]

theorem not_ml_three (B : Real M) : PiThree B (fun r => ¬MartinLof B r) := by
  obtain ⟨p,g⟩ := prior (TLe.refl B)
  obtain ⟨q,h⟩ := last_op M
  obtain ⟨f,W,t,u,v⟩ := native_three (universal (two_pos (strike_test p q))) B
  refine ⟨_,_,t,u,fun r => ?_⟩
  rw [← v]
  simp only [strike_exact (g r) (h B r),not_exists,not_not]

theorem budget_cover (h : Budget W) (k : N M) : Thin (AllOpen W) k := by
  refine ⟨W,(bound_iff _ _).mpr fun n => ?_,fun _ u => u k⟩
  have t := h k n
  rw [stretch_s] at t
  exact ll (leP _ _) t

theorem WeakThree.random (p : WeakThree B R) : MartinLof B R := by
  obtain ⟨W,_,_,_,b,_,_,_,_,_,h,_⟩ := Oracle.universal_test B
  apply byContradiction
  exact p _ (not_ml_three B) fun k => (budget_cover b k).sub
    (fun r g => not_not.mp (mt (h r).mpr g))

/-- All effective Pi-three sections occur among these internal codes. -/
def Class (X : Real M) (e : N M) (r : Real M) :=
  ∀ i, ∃ j, ¬ ∃ t w, Finite.Out X e (cp (cp i j) t) (cp 1 w) ∧ InCyl r w

theorem coded_class {E : Real M → Prop} (h : PiThree X E) : ∃ e, E = Class X e := by
  obtain ⟨f,W,p,b,x⟩ := h
  obtain ⟨e,u⟩ := Finite.compile p
  refine ⟨e,funext fun r => propext ?_⟩
  rw [x]
  apply forall_congr'
  intro i
  apply exists_congr
  intro j
  apply not_congr
  unfold Enumerates at b
  unfold Finite.Implements at u
  simp only [OpenAt,b,u]
  exact ⟨fun ⟨w,⟨t,p⟩,g⟩ => ⟨t,w,p,g⟩,fun ⟨t,w,p,g⟩ => ⟨w,⟨t,p⟩,g⟩⟩

theorem class_def (X : Real M) : ChoiceDef M (Class X) := by
  intro Γ C E R e r
  apply D.allN
  apply D.exN
  apply D.neg
  apply D.exN
  apply D.exN
  let i := (Num.norm (V.last C)).up.up.up
  let j := (Num.norm (V.last C.up)).up.up
  let t := (Num.norm (V.last C.up.up)).up
  let w := Num.norm (V.last C.up.up.up)
  exact (Finite.outD X e.up.up.up.up ((i.cp j).cp t) ((Num.const 1).cp w)).and
    (inCylD r.up.up.up.up w)

def NullPart (X : Real M) (e : N M) (r : Real M) :=
  (∀ k, Thin (Class X e) k) ∧ Class X e r

theorem nullpart_def (X : Real M) : ChoiceDef M (NullPart X) := by
  intro Γ C E R e r
  apply D.and _ (class_def X e r)
  apply D.allN
  apply D.exR
  exact costD (class_def X) e.up.up (Num.norm (V.last C)).up (RV.view (V.last C.up))

theorem weak_conull (ad : AD M) (X : Real M) (k : N M) :
    Thin (fun r => ¬WeakThree X r) k := by
  have v (e : N M) : Thin (NullPart X e) (plus k (S e)) := by
    by_cases b : ∀ j, Thin (Class X e) j
    · exact (b _).sub fun _ h => h.2
    exact (budget_cover (Classical.choose_spec (FirstJump.Prescribed.Internal.partial_test X).2).2
      _).sub fun _ h => (b h.1).elim
  apply (thin_sum ad (nullpart_def X) v).sub
  intro r h
  apply byContradiction
  intro u
  apply h
  intro E p t g
  obtain ⟨e,rfl⟩ := coded_class p
  exact u ⟨e,t,g⟩

end CohenWords.Internal
