import GridCarrier1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

open IU16411.Top
variable (H P : GroupCode M) {t T B S : M.obj}

def IncludesCylinders (M : ZFCModel.{0}) (k t X C : M.obj) :=
  M.mem X C ∧ Closed M C ∧
    (∀ i V U, M.mem i k → M.mem V t → Cylinder M X i V U → M.mem U C) ∧
    ∀ U, (∀ x, M.mem x U → ∃ V, M.mem V C ∧ M.mem x V ∧ M.sub V U) → M.mem U C

def InitialOpens (M : ZFCModel.{0}) (k t X T : M.obj) :=
  ∀ U, M.mem U T ↔ ∀ C, IncludesCylinders M k t X C → M.mem U C

theorem dInitial (M : ZFCModel.{0}) (k t X T : Nat) :
    M.D (fun s => InitialOpens M (s k) (s t) (s X) (s T)) := by
  unfold InitialOpens IncludesCylinders Closed Meet Cylinder Visits
  sets16410

theorem grid_opens (g : Grid H P t T B S) : InitialOpens M M.K t P.carrier T := by
  have self : IncludesCylinders M M.K t P.carrier T := by
    refine ⟨g.full,g.span.closed g.base,?_,fun _ a => locally_open g.group a⟩
    intro i V U hi hv u
    apply locally_open g.group
    intro x hx
    have k := (u x).mp hx
    obtain ⟨L,b,y,h⟩ := g.proj _ hi _ hv _ k.1 ((cyl g.point hi u k.1).mp hx)
    exact ⟨L,b,y,fun z hz => (cyl g.point hi u (g.group.subsets L b z hz)).mpr (h z hz)⟩
  intro U
  refine ⟨?_,fun h => h T self⟩
  intro h C c
  have l : M.sub B C := by
    apply g.base.least C c.1 _ c.2.1
    intro V v
    obtain ⟨i,W,hi,w,z⟩ := g.generator V v
    exact c.2.2.1 _ _ _ hi w z
  apply c.2.2.2
  intro x hx
  obtain ⟨V,v,y,z⟩ := ((g.span _).mp h).2 _ hx
  exact ⟨V,l V v,y,z⟩

end IU1796.History
