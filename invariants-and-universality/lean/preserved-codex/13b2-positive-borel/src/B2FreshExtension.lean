import B2ChosenAlphabet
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
variable {gs : Set V.obj} {z : Generic (levyOrder V δ) gs}

theorem freshRows.in_extension {F : (extension (levyPresentation V δ) z).obj}
    (t : freshRows V δ A J) (v : V.mem a δ) (h : moveReadback V z ρ F) :
    let e := checkInclusion (levyPresentation V δ) z
    let E := extension (levyPresentation V δ) z
    ∀ b, E.mem b E.omega → ∃ n x, E.mem n E.omega ∧ E.mem b n ∧
      V.mem x δ ∧ V.mem x A ∧ E.app F n = e.j (V.app ρ x) ∧
      ∀ i, E.mem i n → ∃ y, V.mem y δ ∧ V.atPair J y x ∧ E.app F i = e.j (V.app ρ y) := by
  intro e E b w
  rw [←e.natural] at w
  obtain ⟨c,cw,rfl⟩ := (e.members _ _).mp w
  obtain ⟨D,d,g⟩ := t.dense v cw
  obtain ⟨p,l,s⟩ := z.meets g
  obtain ⟨⟨k,_,m⟩,n,x,nw,j,r,t,u⟩ := (d _).mp s
  refine ⟨e.j n,x,e.natural ▸ (e.mem _ _).mpr nw,(e.mem _ _).mpr j,
    (pair_domain m.map t).2,r,h _ l _ _ t,?_⟩
  intro i b
  obtain ⟨k,q,rfl⟩ := (e.members _ _).mp b
  obtain ⟨y,c,a⟩ := u k q
  exact ⟨y,(pair_domain m.map c).2,a,h _ l _ _ c⟩

open IU13B1.Large

theorem woodin_alphabet_readback (w : Woodin V δ) :
    ∃ H ρ, levels V δ H ∧ V.Map ρ δ (V.app H δ) ∧ V.InjOn ρ δ ∧ V.Onto ρ δ (V.app H δ) ∧
      ∀ G, ∀ z : Generic (levyOrder V δ) G,
        let e := checkInclusion (levyPresentation V δ) z
        let E := extension (levyPresentation V δ) z
        ∃ F, moveAlphabet E (e.j (V.app H δ)) F ∧ moveReadback V z ρ F := by
  obtain ⟨h,H,l,_⟩ := w
  obtain ⟨ρ,m,j,k⟩ := inaccessible_rank_enumeration h l
  exact ⟨H,ρ,l,m,j,k,fun _ s => moveReadback.make s ⟨_,h.2.1⟩ m k⟩


end IU13B2.Dyadic.InternalTree.Loom
