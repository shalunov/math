import B2OwnPathRead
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


variable {J₁ U₁ E₁ C₁ R₁ F₁ A₁ L₀ L₁ D₀ D₁ E₀ W₀ R₀ : V.obj}
variable {a₂ : issuedArena G a₀ ξ}

variable {M₁ M₂ J₂ x₁ y₁ X₁ X₂ O₁ O₂ R₂ : V.obj}
variable {s₁ : arenaSetup a₂ D i J K F A f}

variable {s₂ s₃ s₄ : turnState V} {b₂ b₃ b₄ : turnRecord V} {bit : Prop}

variable {a₄ : V.obj → turnState V} {b₅ : V.obj → turnRecord V}

/-- A graph in V itself enumerates the coordinate at every time. -/
def timeCode (V : ZFCModel.{0}) (r : V.obj → V.obj) :=
  ∃ h U, V.Map h V.omega U ∧ ∀ n, V.mem n V.omega → V.app h n = r n

structure turnLine (a : issuedArena G a₀ ξ) (D i J f x y : V.obj)
    (u : V.obj → turnState V) (v : V.obj → turnRecord V) : Prop where
  origin : u V.empty = turnState.start a D i
  time : ∀ n, V.mem n V.omega → (u n).n = n
  live : ∀ n, V.mem n V.omega → turnState.live a D J (u n)
  action : ∀ n, V.mem n V.omega → turnLink a D f (u n) (u (V.succ n)) (v n)
  first : ∀ n, V.mem n V.omega → MatchesWord V x (u n).x n
  second : ∀ n, V.mem n V.omega → MatchesWord V y (u n).y n
  rows : timeCode V (fun n => (u n).R)

theorem turnLine.oldRow (h : turnLine a₂ D i J f x y a₄ b₅)
    (w : V.mem n V.omega) (q : V.mem p n) : V.app (a₄ n).R p = (b₅ p).row := by
  obtain ⟨U,_,m,t⟩ := h.rows
  have spec (i₀) (u : V.mem i₀ V.omega) (r : V.mem p i₀) :
      V.atPair (a₄ i₀).R p (V.app (a₄ i₀).R p) ∧
        ∀ z, V.atPair (a₄ i₀).R p z → V.app (a₄ i₀).R p = z := by
    obtain ⟨_,b⟩ := pathNow.rows (h.live i₀ u)
    rw [h.time _ u] at b
    exact ⟨(b.2 _ r).2,fun _ v => map_at b v⟩
  obtain ⟨B,s⟩ := V.cut V.omega (push p (push (b₅ p).row (V.env U)))
    (fun z => V.mem (z 1) (z 0) ∧ ∃ a, V.atPair (z 3) (z 0) a ∧ ¬ V.atPair a (z 1) (z 2))
    (by sets16410)
  have bad (j) : V.mem j B ↔ V.mem j V.omega ∧ V.mem p j ∧ V.app (a₄ j).R p ≠ (b₅ p).row := by
    rw [s]
    refine and_congr_right fun l => and_congr_right fun d => ?_
    change (∃ a, V.atPair U j a ∧ ¬ V.atPair a p (b₅ p).row) ↔ _
    constructor
    · rintro ⟨a,g,b⟩ e
      rw [←map_at m g,t j l,←e] at b
      exact b (spec j l d).1
    intro z
    refine ⟨_,(m.2 j l).2,?_⟩
    rw [t j l]
    exact fun u => z ((spec j l d).2 _ u)
  by_contra miss
  obtain ⟨k,entry,prior⟩ := V.laws.foundation _ (nonempty_set ((bad _).mpr ⟨w,q,miss⟩))
  obtain ⟨kw,pk,v⟩ := (bad _).mp entry
  rcases omega_split kw with rfl|⟨j,jw,rfl⟩
  · exact V.laws.empty_spec _ pk
  have g := (h.action j jw).entries (h.live j jw)
  rw [h.time _ jw] at g
  rcases (V.mem_succ _ _).mp pk with l|rfl
  · exact prior j (at_top _ _) ((bad _).mpr ⟨jw,l,fun e => v ((g.2 p l).trans e)⟩)
  exact v g.1

end IU13B2.Dyadic.InternalTree.Loom
