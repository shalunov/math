import B2ShortRank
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

def typeColumn (V : ZFCModel.{0}) (H κ U : V.obj) :=
  V.sub U H ∧ ∀ β x, V.atPair U β x ↔ (V.mem β κ ∨ β = κ) ∧ V.atPair H β x

theorem typeColumn.cut (V : ZFCModel.{0}) (H κ : V.obj) :
    ∃ U, typeColumn V H κ U ∧
      ∀ z, V.mem z U → ∃ β x, (V.mem β κ ∨ β = κ) ∧ z = V.ordered β x := by
  obtain ⟨U,r⟩ := V.cut H (V.env κ)
    (fun s => ∃ β x, (V.mem β (s 1) ∨ β = s 1) ∧ s 0 = V.ordered β x) (by sets16410)
  refine ⟨U,⟨fun _ p => ((r _).mp p).1,?_⟩,fun _ p => ((r _).mp p).2⟩
  intro β x
  constructor
  · intro p
    obtain ⟨m,a,b,l,e⟩ := (r _).mp p
    change V.ordered β x = V.ordered a b at e
    exact ⟨(ordered_inj e).1.symm ▸ l,m⟩
  exact fun p => (r _).mpr ⟨p.2,β,x,p.1,rfl⟩

def columnInside (V : ZFCModel.{0}) (X H κ U : V.obj) :=
  ∀ β, V.mem β X → ∀ x, V.mem x X →
    (graphIn V X U β x ↔ (V.mem β κ ∨ β = κ) ∧ graphIn V X H β x)

theorem columnInside.form (V : ZFCModel.{0}) :
    Adm V (fun X v => columnInside V X (v 0) (v 1) (v 2)) := by
  have a := graphIn_adm V 0 3 4 (by decide) (by decide) (by decide)
  have b := graphIn_adm V 2 3 4 (by decide) (by decide) (by decide)
  have c := (Emb.member V 3 1).or (Emb.equal V 3 1)
  refine ((b.iff (c.and a)).all 4 |>.all 3).congr ?_
  intro X s
  simp (disch := decide) only [columnInside,Function.update_self,Function.update_of_ne]

theorem typeColumn.image (p : typeColumn V H κ U)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (hx : V.mem H X) (kx : V.mem κ X) (ux : V.mem U X)
    (a : V.mem β Y) (b : V.mem x Y) (c : V.mem β (V.app j κ)) :
    V.atPair (V.app j U) β x ↔ V.atPair (V.app j H) β x := by
  have s : columnInside V X H κ U := by
    intro k v t w
    exact (graphIn_iff tx ux v w).trans ((p.2 _ _).trans
      (and_congr_right fun _ => (graphIn_iff tx hx v w).symm))
  have r : columnInside V Y (V.app j H) (V.app j κ) (V.app j U) :=
    (e.transfer3 (columnInside.form V) hx kx ux).mp s
  exact (graphIn_iff ty (e.1.2 _ ux).1 a b).symm.trans ((r _ a _ b).trans
    (Iff.trans ⟨And.right,fun q => ⟨.inl c,q⟩⟩ (graphIn_iff ty (e.1.2 _ hx).1 a b)))

end IU13B2.Dyadic.InternalTree.Loom
