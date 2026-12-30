import B2OwnStepMoved
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}



theorem storedCut.occurs
    (path : storedCut V D T i' δ a₀.H κ ρ) (s : Inaccessible V κ)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q) (l : Woodin V δ)
    (sym : entrySymbol G c) (fc : fullSymbol G Z₂) (q₀ : bendSymbol G q)
    (args : bendArgs V Z₀ Z₂) (stock : V.mem Z₀ (V.app a₀.H κ))
    (kd : V.mem K D) (ld : V.mem L D) :
    everyOccurrence V T (readKit G) δ (V.app i' K) (V.app i' L) c Z₂ q Z₀ := by
  have p := path.path
  have kδ := l.1.1.1.1 _ path.small _ path.below
  obtain ⟨H₁,v₁⟩ := a₀.levelsOk.restrict l.1.1.1 kδ
  have eq := a₀.levelsOk.agree v₁ l.1.1.1 (below_top kδ) (at_top _ _)
  have sub := p.source _ (p.root.contains _ (column_level a₀.levelsOk kδ))
  have fix := path.low s
  rw [eq] at fix sub stock
  have lo := readKit.low G (rowLimit.card s.1 v₁ s.2.1)
  have y := v₁.trans s.1.1 (at_top _ _) _ (column_codes G s v₁)
  have r := h.coversOccurrences l sym fc q₀ args p.root.contains p.source
  have z := r.shift p.arrow p.source p.target (fun n => sub _ (lo n)) (fun n => fix _ (lo n))
    p.height kd ld (sub _ (y _ sym.1)) (sub _ (y _ fc.1)) (sub _ (y _ q₀.1)) (sub _ stock)
  rwa [p.fixed,fix _ (y _ sym.1),fix _ (y _ fc.1),fix _ (y _ q₀.1),fix _ stock] at z

theorem storedCut.localRequest
    (path : storedCut V D T i' δ a₀.H κ ρ) (s : Inaccessible V κ)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q) (l : Woodin V δ)
    (sym : entrySymbol G c) (fc : fullSymbol G Z₂) (q₀ : bendSymbol G q)
    (args : bendArgs V Z₀ Z₂) (stock : V.mem Z₀ (V.app a₀.H κ)) (table : V.Map Z₀ V.omega (V.app a₀.H κ))
    (kd : V.mem K D) (ld : V.mem L D) (md : V.mem μ δ) (km : V.mem κ μ) (stored : V.atPair Y q Z₀)
    (pr : proposedWord V T (readKit G) c m ν p k n u v N)
    (old : V.atPair (V.app i' L) (V.ordered x (V.ordered μ Y)) α)
    (fw : V.sub x y) (tag : V.atPair (V.app i' K) (V.ordered y m) α) :
    ∃ χ, V.mem χ δ ∧ ∃ z, V.mem z T ∧
      letterRequest V T (readKit G) c m ν p k n u v N χ z ∧ stretches V T δ V.omega μ Y Z₂ χ z := by
  have r := path.occurs s h l sym fc q₀ args stock kd ld
  have a := path.path
  have dt : V.mem δ T := a.fixed ▸ (a.arrow.1.2 _ a.height).1
  have m₁ := a.target _ dt _ md
  have o := ord_mem l.1.1.1 md
  obtain ⟨C,cx,lev,tr,_,y₀⟩ := a.tower.1 μ m₁ o
  obtain ⟨z₁,z₂⟩ := path.childLevel path.below
  have y₁ := tr _ (y₀ _ km _ z₁ z₂)
  exact r.receive a.target (a.arrow.1.2 _ kd).1 (a.target _ dt _ l.1.2.1) (a.arrow.1.2 _ ld).1
    md cx lev (fixedMapUp y₁ table) stored old pr fw tag


end IU13B2.Dyadic.InternalTree.Loom
