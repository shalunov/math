import IU8101Split

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace ProductSpace
variable {B : ProductSpace M} {x y z : M.obj} {a b c n m : N M} {P Q : M.obj → Prop}
variable {I J U H K x' y' : M.obj}

def Sec (B : ProductSpace M) (I U x y : M.obj) := M.mem (B.merge I x y) U
def Mark (B : ProductSpace M) (I J U : M.obj) (b : N M) (x : M.obj) :=
  (B.block J).Local b (B.Sec I U x)

theorem secD (B : ProductSpace M) (I : M.obj) {U x y : Γ → M.obj}
    (u : V A U) (v : V A x) (w : V A y) :
    D A (fun t => B.Sec I (U t) (x t) (y t)) := (B.mergeV I v w).mem u

theorem markD (B : ProductSpace M) (I J : M.obj) {U x : Γ → M.obj} {b : Γ → N M}
    (u : V A U) (j : Num A b) (v : V A x) :
    D A (fun t => B.Mark I J (U t) (b t) (x t)) :=
  (B.block J).localD (P:=fun z => B.Sec I (U z) (x z)) j
    (B.secD I u.up.up v.up.up (V.last _))

/-- Definability of the literal piChart sigma-algebra condition. -/
def SigmaOn (B : ProductSpace M) (W : M.obj) :=
  let has := fun E => M.sub E B.Y ∧ M.mem E W
  (∀ E, M.sub E B.Y → B.Open (fun x => M.mem x E) → M.mem E W) ∧
  (∀ E, has E → ∀ H, M.sub H B.Y → (∀ x, M.mem x B.Y → (M.mem x H ↔ ¬ M.mem x E)) → M.mem H W) ∧
  (∀ E H, has E → has H → ∀ K, M.sub K B.Y →
      (∀ x, M.mem x B.Y → (M.mem x K ↔ M.mem x E ∧ M.mem x H)) → M.mem K W) ∧
  (∀ G, (∀ i : N M, has (read M G i.v)) → ∀ E, M.sub E B.Y →
      (∀ x, M.mem x B.Y → (M.mem x E ↔ ∃ i : N M, M.mem x (read M G i.v))) → M.mem E W)

theorem sigmaOn (B : ProductSpace M) (W : M.obj) : B.SigmaOn W ↔ B.chart.Sigma W := by
  constructor
  · rintro ⟨o,u,v,t⟩
    exact ⟨fun E e h => o E e ((Open.equiv B (fun x => M.mem x E)).mpr h),
      fun E e H h k => u E e H h (fun x hx => k ⟨x,hx⟩),
      fun E H e h K l k => v E H e h K l (fun x hx => k ⟨x,hx⟩),
      fun G g E e k => t G g E e (fun x hx => k ⟨x,hx⟩)⟩
  intro s
  exact ⟨fun E e o => s.opens E e ((Open.equiv B _).mp o),
    fun E e H h k => s.negate E e H h (fun x => k _ x.property),
    fun E H e h K l k => s.inter E H e h K l (fun x => k _ x.property),
    fun G g E e k => s.union G g E e (fun x => k _ x.property)⟩

theorem sigmaD (B : ProductSpace M) {W : Γ → M.obj} (v : V A W) :
    D A (fun t => B.SigmaOn (W t)) := by
  unfold SigmaOn
  dsimp only
  unfold Open Sets.sub
  repeat' first | with_reducible apply nearD | fo2

theorem measurableD (B : ProductSpace M) {P : Γ → M.obj → Prop}
    (d : D A.up.up.up (fun z => P z.1.1.1 z.2)) :
    D A (fun z => B.chart.Borel (fun x => P z x.val)) := by
  have k : D A (fun z => ∀ W, B.SigmaOn W → ∃ E, (M.sub E B.Y ∧ M.mem E W) ∧
      ∀ x, M.mem x B.Y → (M.mem x E ↔ P z x)) := by
    apply D.all
    apply D.imp (B.sigmaD (V.last _))
    apply D.ex
    apply D.and
    · unfold Sets.sub
      fd
    apply D.all
    exact ((V.last _).mem (V.const B.Y)).imp (((V.last _).mem (V.last _).up).iff d)
  apply k.congr
  intro z
  constructor
  · intro h W w
    obtain ⟨E,e,l⟩ := h W ((B.sigmaOn _).mpr w)
    exact ⟨E,e,fun x => l _ x.property⟩
  intro h W w
  obtain ⟨E,e,l⟩ := h W ((B.sigmaOn _).mp w)
  exact ⟨E,e,fun x hx => l ⟨x,hx⟩⟩

def Classified (B : ProductSpace M) (I J U : M.obj) :=
  (∀ x, M.mem x (B.block I).Y → (B.block J).BP (B.Sec I U x)) ∧
  ∀ b, (B.block I).chart.Borel (fun x => B.Mark I J U b x.val)

theorem classifiedD (B : ProductSpace M) (I J : M.obj) : D (base M) (B.Classified I J) := by
  unfold Classified
  apply D.and
  · apply D.all
    apply D.imp ((V.last _).mem (V.const _))
    apply (B.block J).bpD (A:=(base M).up) (P:=fun z => B.Sec I z.1 z.2)
    exact B.secD I (V.root M).up.up.up.up.up (V.last _).up.up.up.up (V.last _)
  apply D.allN
  apply (B.block I).measurableD (A:=(base M).up) (P:=fun z x => B.Mark I J z.1 (asN M z.2) x)
  exact B.markD I J (V.root M).up.up.up.up (Num.norm (V.last _)).up.up.up (V.last _)

theorem Classified.test (t : B.Classified I J U) (b : N M) :
    Test (B.block I).chart (B.Mark I J U b) :=
  test_of_borel (B.markD _ _ (V.const _) (Num.const _) (V.root M)) (t.2 b)

theorem Local.congr (e : ∀ y, M.mem y B.Y → (P y ↔ Q y)) :
    B.Local b P ↔ B.Local b Q :=
  ⟨fun v => v.mono (B.ref_self _) fun y hy => (e y hy).mp,
   fun v => v.mono (B.ref_self _) fun y hy => (e y hy).mpr⟩

theorem Local.inter : B.Local b (fun x => P x ∧ Q x) ↔ B.Local b P ∧ B.Local b Q := by
  refine ⟨fun h => ⟨h.mono (B.ref_self _) (fun _ _ => And.left),
    h.mono (B.ref_self _) (fun _ _ => And.right)⟩,fun h => ?_⟩
  apply (Small.union h.1 h.2).mono
  intro x _ l
  by_cases z : P x
  · exact .inr ⟨l.1,fun q => l.2 ⟨z,q⟩⟩
  exact .inl ⟨l.1,z⟩
end ProductSpace
end IU8101.FO
