import B2NeighborNecessary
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

variable {C EL ER ML MR Fl Fr Bdy : V.obj}

variable (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)

variable (l : Woodin V δ) (symbol : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (o : V.Ordinal θ) (dt : V.mem δ θ)

/-- The two old total maps store the initial data. Their values after
    the first coordinate are irrelevant to this prefix. -/
def savedOpening (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X τ W A j i K L Q θ m κ N β μ Y Z : V.obj) (I J : a.ext.obj) :=
  a.ext.Map I a.ext.omega a.ext.omega ∧
  a.ext.Map J a.ext.omega (a.emb.j (V.app a.H δ)) ∧
  a.ext.app a.F (a.ext.app I a.ext.empty) = a.emb.j m ∧
  moveTag V m κ V.empty V.empty V.empty N ∧
  rootOffer G a d c X τ W A j K (a.emb.j m) ∧
  a.emb.j (V.ordered μ Y) = a.ext.app J a.ext.empty ∧
  V.mem κ μ ∧ highRow G a d X V.empty τ W A j i L β μ Y ∧
  acceptedShift a Q m κ μ Y Z θ

include h l symbol d₀ o dt in
theorem firstBook.start
    (pr : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy)
    (e₀ : a₀.ext.mem oo a₀.ext.omega) :
    ∃ m κ N β μ Y Z I J, a₀.ext.mem oo (a₀.ext.app I a₀.ext.empty) ∧
      savedOpening G a₀ d c X τ W A₀ j i K L Q θ m κ N β μ Y Z I J := by
  obtain ⟨_,_,nodes⟩ := sectionLevels.passes.mpr pr
  have z := a₀.ext.laws.infinity.1.1
  obtain ⟨_,w,_⟩ := nodes _ z
  obtain ⟨e,lt,m,κ,N,Z,β,μ,Y,hit,read,tag,rt,k,row,acc⟩ := h.opening l symbol d₀ w e₀ o dt
  have sm := ((h.book.reply _ _ _).mp row.late).2.1
  obtain ⟨I,p⟩ := intrinsic_seed_constant_map (D := a₀.ext.omega) hit.1
  obtain ⟨J,q⟩ := intrinsic_seed_constant_map (D := a₀.ext.omega) ((a₀.emb.mem _ _).mpr sm)
  have eq := map_at p.1.map (p.2 _ z)
  exact ⟨m,κ,N,β,μ,Y,Z,I,J,by rwa [eq],p.1.map,q.1.map,by rwa [eq],tag,rt,
    (map_at q.1.map (q.2 _ z)).symm,k,row,acc⟩

theorem projection_first_child (pr : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy) :
    ∃ u v f w, entryBack a₀.emb ξ X xx yy (a₀.emb.j (V.succ V.empty)) w (V.succ V.empty) u v f := by
  obtain ⟨_,_,nodes⟩ := sectionLevels.passes.mpr pr
  obtain ⟨w,b,_⟩ := nodes _ ((rank_nat a₀.emb).mpr (V.laws.infinity.1.2 _ V.laws.infinity.1.1))
  obtain ⟨_,u,v,f,r⟩ := entryBack.make b.1 b.2.2 (((sectionLevels.read _ _ _ _).2 _ b.1 _).mp b.2.1)
  obtain rfl := a₀.emb.inj _ _ r.2.2.2.2.1
  exact ⟨u,v,f,w,r⟩


end IU13B2.Dyadic.InternalTree.Loom
