import B2ShiftPreparation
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

/-- A row of the real lower table at the selected word and height.
    No critical point appears in its definition. -/
def shiftBank (a : actualAlphabet V δ) (f β L P : V.obj) :=
  V.sub P (V.app a.H δ) ∧ ∀ r, V.mem r P ↔ V.atPair L (V.ordered f r) β

theorem descentBook.bank (h : descentBook G a₀ X ξ τ W A j B K L Q) (f β : V.obj) :
    ∃ P, shiftBank a₀ f β L P := by
  obtain ⟨P,z⟩ := V.cut (V.app a₀.H δ) (push L (push f (V.env β)))
    (fun s => ∃ w, w = V.ordered (s 2) (s 0) ∧ V.atPair (s 1) w (s 3)) (by sets16410)
  refine ⟨P,fun _ q => ((z _).mp q).1,?_⟩
  intro r
  constructor
  · intro u
    obtain ⟨_,e,v,b⟩ := (z _).mp u
    exact v ▸ b
  exact fun b => (z _).mpr ⟨((h.reply _ _ _).mp b).2.1,_,rfl,b⟩

theorem descentBook.openingSection
    (h : descentBook G a₀ X ξ τ W A j B K L Q)
    (y : moveTag V m κ p V.empty V.empty N)
    (z : V.atPair K (V.ordered V.empty m) j)
    (a : V.mem (V.succ (V.succ β)) j) (b : shiftBank a₀ V.empty β L P) :
    ∀ ν x, V.mem ν κ → V.atPair P ν x → V.atPair Q m (V.ordered ν x) := by
  intro ν x v t
  have r := (b.2 _).mp t
  refine (h.rule.2 _ _ ((h.upper _ _ _).mp z).2.1 (b.1 _ t)).mpr ⟨⟨_,_,_,_,y,rfl,v⟩,?_⟩
  rintro f _ _ α _ rfl rfl _ s _
  obtain ⟨_,_,_,_,κ',p',n,v,N',e,_,a₁,r'⟩ := (h.upper _ _ _).mp s
  have eq := (y.inj (κ := κ) (μ := κ') (q := p') (i := n) (u := v) (T := N') e).2.2.1
  have g₁ : f = V.empty := by
    subst n
    exact V.map_ext a₁ (blankWord V ξ) (fun x w => (V.laws.empty_spec x w).elim)
  rw [r' eq.symm,g₁]
  exact ⟨β,_,_,r,rfl,rfl,a⟩

end IU13B2.Dyadic.InternalTree.Loom
