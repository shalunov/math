import IU11121RowsRunPlan
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {R : V.obj} {side : Bool}

open IU11121 (PosRat RatLT)
variable {z₀ z₁ l₀ r₀ l₁ r₁ l₂ r₂ : V.obj}

variable {d₀ d₁ w₀ w₁ U₀ U₁ : V.obj}

variable {b' c' g' : V.obj}

open IU16410.CohenRealization
variable {ι : V.obj → W.obj} {G₀ : Set V.obj}
variable {F₁ Z₁ w₁' J₁ : W.obj}

theorem plan_hits (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (sq : V.Product V.omega V.omega J) (sp₀ : Space V J Z) (sub : V.sub A Z)
    (tq : InternalTree.Tree V.toSets κ Φ N q U v)
    (hits : ∀ s, V.mem s U → ∃ x, V.mem x A ∧ MatchesTape V p T s x)
    (gen : Generic (InternalTree.order V.toSets κ Φ N) G₀) (mq : q ∈ G₀)
    (h : BaseChange V W ι) {F Z₁ : W.obj}
    (mat : GenericMatrix V G₀ W ι F) (sp : Space W (ι J) Z₁) :
    ∃ w, W.mem w Z₁ ∧ Adherent W (ι J) (ι A) w ∧ MatchesTape W (ι p) (ι T) F w := by
  obtain ⟨R,rr⟩ := V.relate U A (push p (V.env T))
    (fun z => MatchesTape V (z 2) (z 3) (z 0) (z 1)) (by apply matchesTapeD std)
  change V.Rel U A R (MatchesTape V p T) at rr
  have az : W.sub (ι A) Z₁ := by
    intro u mu
    obtain ⟨a,ma,rfl⟩ := (h.members _ _).mp mu
    apply (sp _).mpr
    rw [← h.two]
    exact h.map ((sp₀ _).mp (sub _ ma))
  obtain ⟨w,mw,adh,ap⟩ := matrix_witness sp az (U:=ι U) (F:=F) (R:=ι R) (by
    intro i mi
    obtain ⟨k,mk,rfl⟩ := h.naturals mi
    obtain ⟨s,ms,sf,y,sy⟩ := matrix_branch sc gen h mat mq tq k mk
    obtain ⟨x,mx,hit⟩ := hits s ms
    exact ⟨_,(h.mem _ _).mpr ms,sf,⟨_,(h.edge _ _ _).mpr sy⟩,_,
      (h.mem _ _).mpr mx,(h.edge _ _ _).mpr ((rr.2 _ _ ms mx).mpr hit)⟩)
  exact ⟨w,mw,adh,approached_matches sc sq sp₀ (sub) tree tq rr
    gen h mat mq ((sp _).mp mw) ap⟩

theorem SameBits.adhere (bc : BaseChange V W ι) (sp : Space V L Z)
    (sub : V.sub C Z) (mw : V.mem w Z) (hl : V.sub H L)
    (same : ∀ z, V.mem z C → SameBits V H z w)
    (near : Adherent W (ι L) (ι C) y₁) : SameBits W (ι H) y₁ (ι w) := by
  intro i mi
  obtain ⟨j,mj,rfl⟩ := (bc.members _ _).mp mi
  obtain ⟨x,mx,e⟩ := near _ (Forcing.finite_singleton W.laws ((bc.mem _ _).mpr (hl _ mj)))
  obtain ⟨z,mz,rfl⟩ := (bc.members _ _).mp mx
  rw [← e _ ((singleton_iff W.laws _ _).mpr rfl),bc.app ((sp _).mp (sub _ mz)) (hl _ mj),
    bc.app ((sp _).mp mw) (hl _ mj),same _ mz _ mj]

end
end IU11121.Spectra.FreshRows
