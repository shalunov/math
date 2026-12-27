import IU8101Total

/-! First-order definability on the very same product chart. This allows
AD choice on real names for countably many blocks at once. -/
open IU16410 IU823FO IU8111
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

theorem partV (X : M.obj) {I : Γ → M.obj} (a : V A I) :
    V A (fun z => Part M X (I z)) := by
  unfold Part On
  apply V.pick (V.const _)
  fo

def AllPt (M : Model.{u}) (Y : M.obj) (T : M.obj → Prop) := ∀ x : Pt M Y, T x.val

theorem allPtD {Y : Γ → M.obj} {T : Γ → M.obj → Prop} (y : V A Y)
    (d : D A.up (fun z => T z.1 z.2)) : D A (fun a => AllPt M (Y a) (T a)) :=
  (D.all (r:=fun a x => M.mem x (Y a) → T a x) (((V.last _).mem y.up).imp d)).congr
    fun _ => ⟨fun h x => h x.val x.property,fun h x hx => h ⟨x,hx⟩⟩

def Algebra (M : Model.{u}) (X Dm I W : M.obj) :=
  let Y := Part M X I
  let has := fun E => M.sub E Y ∧ M.mem E W
  (∀ E, M.sub E Y → AllPt M Y (fun x => M.mem x E → ∃ n : N M,
      AllPt M Y (fun y => (∀ i : N M, M.mem i.v I →
        Close M (read M Dm i.v) n (read M x i.v) (read M y i.v)) → M.mem y E)) → M.mem E W) ∧
  (∀ E, has E → ∀ H, M.sub H Y → AllPt M Y (fun x => M.mem x H ↔ ¬ M.mem x E) → M.mem H W) ∧
  (∀ E H, has E → has H → ∀ K, M.sub K Y →
      AllPt M Y (fun x => M.mem x K ↔ M.mem x E ∧ M.mem x H) → M.mem K W) ∧
  (∀ G, (∀ i : N M, has (read M G i.v)) → ∀ E, M.sub E Y →
      AllPt M Y (fun x => M.mem x E ↔ ∃ i : N M, M.mem x (read M G i.v)) → M.mem E W)

theorem algebra_iff (M : Model.{u}) (X Dm I W : M.obj) :
    Algebra M X Dm I W ↔ (product M X Dm I).Sigma W :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.opens,h.negate,h.inter,h.union⟩⟩

theorem algebraD (X Dm : M.obj) {I W : Γ → M.obj} (a : V A I) (w : V A W) :
    D A (fun z => Algebra M X Dm (I z) (W z)) := by
  unfold Algebra
  dsimp only
  unfold Sets.sub Close Sets.atPair
  repeat' first | with_reducible apply allPtD | with_reducible apply partV | fo2

theorem borelD (X Dm : M.obj) {I : Γ → M.obj} {P : Γ → M.obj → Prop}
    (a : V A I) (d : D A.up.up.up (fun z => P z.1.1.1 z.2)) :
    D A (fun z => (product M X Dm (I z)).Borel (fun x => P z x.val)) := by
  let B (z : Γ) := product M X Dm (I z)
  have k : D A (fun z => ∀ S, Algebra M X Dm (I z) S →
      ∃ E, (M.sub E (Part M X (I z)) ∧ M.mem E S) ∧
        AllPt M (Part M X (I z)) (fun x => M.mem x E ↔ P z x)) := by
    apply D.all
    apply D.imp (algebraD _ _ a.up (V.last _))
    apply D.ex
    apply D.and
    · unfold Sets.sub
      repeat' first | with_reducible apply partV | fo1
    apply allPtD (partV X a.up.up)
    exact ((V.last _).mem (V.last _).up).iff d
  exact k.congr fun _ => ⟨fun h S σ => h S ((algebra_iff _ _ _ _ _).mpr σ),
    fun h S σ => h S ((algebra_iff _ _ _ _ _).mp σ)⟩

theorem functionsD (X Dm : M.obj) {I F : Γ → M.obj} (a : V A I) (v : V A F) :
    D A (fun z => ∀ i : N M, On M (Part M X (I z)) (read M (F z) i.v) ∧
      ∀ U, (product M X Dm (I z)).Borel ((product M X Dm (I z)).test U) →
       (product M X Dm (I z)).Borel (fun x => M.mem (read M (read M (F z) i.v) x.val) U)) := by
  apply D.allN
  apply D.and
  · unfold On
    repeat' first | with_reducible apply partV | fo2
  apply D.all
  apply D.imp
  · exact borelD X Dm (P:=fun z x => M.mem x z.2) a.up.up
      ((V.last _).mem (V.last _).up.up.up)
  · apply borelD X Dm (P:=fun z x =>
      M.mem (read M (read M (F z.1.1) (asN M z.1.2).v) x) z.2) a.up.up
    fd

theorem enumeratesD (X Dm E : M.obj) {I F : Γ → M.obj} (a : V A I) (v : V A F) :
    D A (fun z => Enumerates M X Dm E (I z) (F z)) := by
  apply D.and
  · unfold On
    fo
  apply D.and (functionsD X Dm a v)
  repeat' first | with_reducible apply partV | with_reducible apply qV | fo2

end IU8101.FO
