import RR.ModelConnections
import RR.ModelLawExtraction
import RR.ModelExpanded
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Assembly
open Listing Listing.Lottery Listing.Lottery.Shift Consumer Chart


open Listing.Lottery.Shift.Energy

def Represented (b W L R E : Real M) (g : Real M → Real M) :=
  let B := law b L
  Expensive B R E (reader M) g ∧ Below B R ∧ ¬Below R B ∧
    ∃ f : Fn M, Brackets f ∧ Rounding.Cube f ∧ Coordinates (Chart.record f) ∧
      Below (Chart.record f) R ∧ Below R (Chart.record f) ∧
      Below B (Chart.record f) ∧ ¬Below (Chart.record f) B ∧
      RR.Internal.Energy.LawGap b W L f (eighth M)

def CatalogRun (base W L E : Real M) (g : Real M → Real M) :=
  ∀ d e b : N M, fourthPower M ≤ b → primaryWidth b ≤ d → auxiliaryWidth b d ≤ e →
    let A := moves (pow_pos d) (pow_pos e)
    ∀ c : Coins A.m, ∃ (U : Real M) (p r : Op M), Bound U (S b) ∧
      (∀ x, ¬OpenAt U (S b) x → ¬AllOpen E x) ∧
      let G := residue (pow d) (pow e) U (S b)
      let J := result A c r G g
      let R := parameter J
      Clean A G ∧ (∀ x, G x → ¬OpenAt U (S b) x) ∧
      WorksOn A g G p r ∧
      BiD J ∧ J = update A c r J ∧
      (∀ x, G x → ∀ y, J x y = visible g x) ∧
      (∀ i, bit R i = 1 ↔ High J (lo i) (sample (hi i)) (lo (hi i))) ∧
      Thin (fun x => G x ∧ ¬ Below (visible g x) (join R (graph x))) (eighth M) ∧
      Simulation A d c p r g G J ∧
      (Thin (fun x => ¬ G x) b ∧
          (¬Thin (fun x => G x ∧ ¬ Below R (visible g x)) (eighth M) ∨ Represented base W L R E g))




theorem catalog_run {b W L E : Real M} {g : Real M → Real M}
    (h : Expanded (law b L) E (reader M) g)
    (t : ∀ R, Expensive (law b L) R E (reader M) g → Represented b W L R E g) :
    CatalogRun b W L E g := by
  intro d e z a l p A c
  obtain ⟨U,u,r,f,v,j,k,i,n,y,m,q,w,o,s,x⟩ := h d e z a l p c
  exact ⟨U,u,r,f,v,j,k,i,n,y,m,q,w,o,s,x.imp_right (t _)⟩

def CatalogFailure (F : Real M → M.obj) (b : Real M) :=
  ∀ W : Real M, ∃ v : Real M, OpenMass.Catalog W v ∧
    let B := law b v
    let q := reader M
    let a := name B q
    ∃ (g : Real M → Real M) (C E : Real M), Field (fun x => (g x).v) ∧
      (∀ x, Reads C x (g x)) ∧ Small E ∧
      (∀ x, ¬AllOpen E x → TLe b (a x) ∧ TLe x (a x) ∧ F (a x) = degree (g x) ∧
        TLe (a x) (g x) ∧ ¬TLe (g x) (a x) ∧ ∀ r, TLe r (g x) → ¬MartinLof (a x) r) ∧
      (∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree x = degree y →
        degree (g x) = degree (g y)) ∧ CatalogRun b W v E g


theorem catalog_failure (ad : AD M) {F : Real M → M.obj} (f : DegreeMap F)
    (h : OnCone (Raises F)) (p : ¬∀ b : Real M, ∃ x, TLe b x ∧ RandomBelow F x) :
    ∃ b, CatalogFailure F b := by
  obtain ⟨b₀,bad⟩ := Classical.not_forall.mp p
  obtain ⟨b₁,raises⟩ := h
  let b := join b₀ b₁
  refine ⟨b,fun W => ?_⟩
  obtain ⟨L,cat,D₀,ff,dd,base,eqn,consume⟩ := RR.Internal.Energy.law_extraction ad b W
  let B := law b L
  let q := reader M
  let a := name B q
  obtain ⟨D₁,d,t⟩ := law_names b L
  obtain ⟨D,s₀,r₀,r₁⟩ := small_union dd d
  obtain ⟨g,C,E,l,r,s,e,w,u⟩ := select_common ad f ff s₀
    (fun x y i j z => eqn x y (r₀ _ i) (r₀ _ j) z)
  have g₀ (x) (o : ¬AllOpen E x) : TLe b (a x) := (base x (r₀ _ (e x o))).1
  have j (x) (o : ¬AllOpen E x) : TLe (a x) (g x) ∧ ¬TLe (g x) (a x) := by
    obtain ⟨y,z,hx,hy⟩ := raises (a x) ((join_r _ _).trans (g₀ x o))
    obtain ⟨c,_⟩ := (degree_eq _ _).mp (z.symm.trans (w x o))
    exact ⟨hx.trans c,fun t => hy (c.trans t)⟩
  have nr (x) (o : ¬AllOpen E x) (y) (c : TLe y (g x)) : ¬MartinLof (a x) y :=
    fun m => bad ⟨a x,(join_l _ _).trans (g₀ x o),g x,y,w x o,c,m⟩
  have miss : ¬∃ x y, ¬AllOpen E x ∧ TLe y (g x) ∧ MartinLof (a x) y :=
    fun ⟨x,y,o,c,m⟩ => nr x o y c m
  have step := barrier ad t d l s (fun x o => r₁ _ (e x o)) u j miss
  refine ⟨L,cat,g,C,E,l,r,s,fun x o => ⟨g₀ x o,(base x (r₀ _ (e x o))).2,w x o,
    (j x o).1,(j x o).2,nr x o⟩,u,catalog_run (expanded (simulated ad l (focus step))) ?_⟩
  intro R z
  have y := consume g E R l s (fun x o => r₀ _ (e x o)) j ⟨_,z.2.1⟩
  obtain ⟨a₁,a₂,F₁,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := y.resolve_left miss
  exact ⟨z,a₁,a₂,F₁,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈ _ z.2.1⟩

theorem catalog_of_not_AD (p : ¬ ADTheorem.{u}) :
    ∃ M : Model.{u}, AD M ∧ DC M ∧ ∃ F : Real M → M.obj, DegreeMap F ∧
      OnCone (Raises F) ∧ ∃ b, CatalogFailure F b := by
  rw [cofinal_iff] at p
  obtain ⟨M,z⟩ := Classical.not_forall.mp p
  obtain ⟨ad,z⟩ := Classical.not_imp.mp z
  obtain ⟨dc,z⟩ := Classical.not_imp.mp z
  obtain ⟨F,z⟩ := Classical.not_forall.mp z
  obtain ⟨f,z⟩ := Classical.not_imp.mp z
  obtain ⟨h,z⟩ := Classical.not_imp.mp z
  exact ⟨M,ad,dc,F,f,h,catalog_failure ad f h z⟩

end Assembly
end RR.Internal
