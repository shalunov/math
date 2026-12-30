import B2SettledOutcome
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

/-- Internal ordinal argument. A smaller image would give a still
    smaller counterexample, namely the image itself. -/
theorem issuerTargetOrdinal (e : Elementary V A T f) (ta : V.isTrans A)
    (tt : V.isTrans T) (o : V.Ordinal κ) (m : V.mem κ A) :
    V.mem κ T ∧ V.sub κ (V.app f κ) := by
  obtain ⟨D,h⟩ := V.cut (V.succ κ) (V.env f)
    (fun s => ∃ y, V.atPair (s 1) (s 0) y ∧ V.mem y (s 0)) (by sets16410)
  change ∀ x, V.mem x D ↔ V.mem x (V.succ κ) ∧ ∃ y, V.atPair f x y ∧ V.mem y x at h
  have z : ¬ V.mem (V.app f κ) κ := by
    intro v
    obtain ⟨x,xD,min⟩ := V.laws.foundation _ (nonempty_set
      ((h _).mpr ⟨at_top _ _,_,(e.1.2 _ m).2,v⟩))
    obtain ⟨xb,y,hit,le⟩ := (h _).mp xD
    have xa : V.mem x A := by
      rcases (V.mem_succ _ _).mp xb with p|rfl
      · exact ta _ m _ p
      · exact m
    have ya := ta _ xa _ le
    have same := map_at e.1 hit
    have p := (e.mem_iff ya xa).mpr le
    rw [same] at p
    exact min y le ((h _).mpr ⟨(ordinal_succ_native o).1 _ xb _ le,_,(e.1.2 _ ya).2,p⟩)
  have b := (ord_compare (e.map_ordinal tt m o) o).resolve_right z
  refine ⟨?_,b⟩
  have a := (e.1.2 _ m).1
  by_cases u : V.mem κ (V.app f κ)
  · exact tt _ a _ u
  have p := (ord_compare o (e.map_ordinal tt m o)).resolve_right u
  have eq := V.laws.ext _ _ fun x => ⟨b x,p x⟩
  exact eq.symm ▸ a


end IU13B2.Dyadic.InternalTree.Loom
