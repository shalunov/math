import IUActualSurvivalCode

/-! The exact transitive closure of the marked parameter already lies in
the relative universe. Replacement collects the least child closures
directly, without any arbitrary choice of a transitive cover. -/

noncomputable section
namespace IU.CardinalFoundation.Survival
open Relative CutTemplate IUActualGroundForcing
universe u

def leastCover (X x T : ZFSet.{u}) : Prop :=
  x ∈ T ∧ T.IsTransitive ∧ ∀ U ∈ X, x ∈ U → U.IsTransitive → ∀ z ∈ T, z ∈ U

variable {I : Type} {a b : Fn.{u} I}

theorem DP.transitive (hb : DF b) :
    DP (I := I) (fun W w => (b W w).IsTransitive) := by
  have d : DP (I := I) (fun W w => ∀ x ∈ b W w, ∀ y ∈ x, y ∈ b W w) := by
    apply DP.ball hb
    apply DP.ball (DF.var (I := I ⊕ Fin 1) (.inr 0))
    exact (DF.var (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).mem hb.up.up
  exact d.congr fun _ _ => ⟨fun h _ hx _ hy => h _ hx _ hy,fun h _ hx _ hy => h.mem_trans hy hx⟩

theorem DP.leastCover (ha : DF a) (hb : DF b) :
    DP (I := I) (fun W w => Survival.leastCover W.X (a W w) (b W w)) := by
  unfold Survival.leastCover
  refine (ha.mem hb).and ((DP.transitive hb).and ?_)
  apply DP.allM
  have t := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  refine (ha.up.mem t).imp ((DP.transitive t).imp ?_)
  apply DP.ball hb.up
  exact (DF.var (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).mem t.up

theorem leastCover_carrier (X x : ZFSet.{u}) :
    leastCover X x (Presentation.carrier x) :=
  ⟨Presentation.root_mem x,Presentation.transitive x,
    fun _ _ hx ht _ hz => Presentation.least ht hx hz⟩

theorem leastCover_eq {X x T : ZFSet.{u}} (h : leastCover X x T)
    (hx : Presentation.carrier x ∈ X) : T = Presentation.carrier x :=
  ZFSet.ext fun z => ⟨h.2.2 _ hx (Presentation.root_mem x) (Presentation.transitive x) z,
    fun hz => Presentation.least h.2.1 h.1 hz⟩

/-- Use ordinary set induction to prove every externally least child
cover is internal before using internal leastness to identify it uniquely. -/
theorem Schemes.carrier_mem {W : Arena.{u}} (s : Schemes W) {x : ZFSet.{u}} (hx : x ∈ W.X) :
    Presentation.carrier x ∈ W.X := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    have child (y) (hy : y ∈ x) := ih y hy (W.tr.mem_trans hy hx)
    obtain ⟨T,hT,spec⟩ := s.replace (I := Fin 0) (fun U _ => leastCover U.X)
      (DP.leastCover (DF.var (I := Fin 0 ⊕ Fin 2) (.inr 0)) (DF.var (I := Fin 0 ⊕ Fin 2) (.inr 1)))
      Fin.elim0 x hx (by
        intro y hy
        exact ⟨_,child y hy,leastCover_carrier _ _,fun _ _ h => leastCover_eq h (child y hy)⟩)
    have member (u) (hu : u ∈ T) : ∃ y ∈ x, u = Presentation.carrier y := by
      obtain ⟨y,hy,h⟩ := (spec u (W.tr.mem_trans hu hT)).mp hu
      exact ⟨y,hy,leastCover_eq h (child y hy)⟩
    let A := ({x} : ZFSet) ∪ ZFSet.sUnion T
    have root : x ∈ A := ZFSet.mem_union.mpr (.inl (ZFSet.mem_singleton.mpr rfl))
    have trans : A.IsTransitive := by
      intro y hy z hz
      apply ZFSet.mem_union.mpr
      right
      rcases ZFSet.mem_union.mp hy with hy | hy
      · obtain rfl := ZFSet.mem_singleton.mp hy
        exact ZFSet.mem_sUnion.mpr ⟨_,(spec _ (child z hz)).mpr
          ⟨z,hz,leastCover_carrier _ _⟩,Presentation.root_mem z⟩
      · obtain ⟨u,hu,hy⟩ := ZFSet.mem_sUnion.mp hy
        obtain ⟨w,_,rfl⟩ := member u hu
        exact ZFSet.mem_sUnion.mpr ⟨_,hu,(Presentation.transitive w).mem_trans hz hy⟩
    have sub : A ⊆ Presentation.carrier x := by
      intro z hz
      rcases ZFSet.mem_union.mp hz with hz | hz
      · rw [ZFSet.mem_singleton.mp hz]
        exact Presentation.root_mem x
      · obtain ⟨u,hu,hz⟩ := ZFSet.mem_sUnion.mp hz
        obtain ⟨w,hw,rfl⟩ := member u hu
        have ht := Presentation.transitive x
        exact Presentation.least ht (ht.mem_trans hw (Presentation.root_mem x)) hz
    have eq : Presentation.carrier x = A :=
      ZFSet.ext fun _ => ⟨fun h => Presentation.least trans root h, fun h => sub h⟩
    rw [eq]
    exact W.base.union (W.base.singleton hx) (W.base.sUnion hT)

variable {θ : Ordinal.{u}} {B x : ZFSet.{u}} {C : ZFSet.{u} → Prop}
  (o : Height θ) (h : Points θ B C)

include o h in
theorem carrier_mem (hx : x ∈ levels B θ) : Presentation.carrier x ∈ levels B θ :=
  (groundSchemes observed B o.lim h.cuts).carrier_mem hx

include o h in
theorem carrier_early (hx : x ∈ levels B θ) :
    ∃ c < θ, Presentation.carrier x ∈ levels B c ∧ Presentation.carrier x ⊆ levels B c := by
  obtain ⟨c,hc,t⟩ := (observed.limit_iff B o.lim _).mp (carrier_mem o h hx)
  exact ⟨c,hc,t,(observed.transitive B c).subset_of_mem t⟩

include o h in
theorem carrier_point (hx : x ∈ levels B θ) :
    ∃ c < θ, C c.toZFSet ∧ Presentation.carrier x ∈ levels B c ∧
      Presentation.carrier x ⊆ levels B c := by
  obtain ⟨a,ha,t,_⟩ := carrier_early o h hx
  obtain ⟨c,hc,lt,pt⟩ := h.2.1 a ha
  have u := observed.monotone B lt.le t
  exact ⟨c,hc,pt,u,(observed.transitive B c).subset_of_mem u⟩

end IU.CardinalFoundation.Survival
