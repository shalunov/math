import B2IssuerContains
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

theorem initialChild.large
    (ch : initialChild G a₀ d c X ξ τ W A₀ j i K L Q θ xx yy II JJ ee m κ) :
    Inaccessible V κ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,r,_⟩ := ch
  obtain ⟨_,_,_,_,rec₁,_⟩ := r
  obtain ⟨_,_,_,_,_,_,_,_,_,g,_,law,_⟩ := rec₁
  obtain ⟨lt,w,card,b⟩ := lawfulWidth.iff.mp law
  exact b.critical g.2.2.2.2.2.2.large g.2.2.2.2.2.2.stages card w lt

include h l symbol d₀ o dt in
theorem firstBook.rankAfter
    (pr : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy)
    (st : savedOpening G a₀ d c X τ W A₀ j i K L Q θ m κ N β μ Y Z II JJ)
    (x₀ : V.mem U (V.app a₀.H δ)) (x₁ : V.mem ν δ) :
    ∃ η, Inaccessible V η ∧ V.mem η δ ∧ V.mem ν η ∧ V.mem U (V.app a₀.H η) ∧
      ∀ p, V.mem p η → seedClosed V p (V.app a₀.H η) := by
  have lev := a₀.levelsOk
  have nu := lev.ordinals l.1.1.1 (at_top _ _) _ x₁
  obtain ⟨ρ,r,lo⟩ := (lev.2 _ (at_top _ _) _).mp (rank_pair_mem l.1 lev x₀ nu)
  obtain ⟨_,_,η,hi,_,ed,w⟩ := h.children l symbol d₀ o dt pr st r
  have big := w.large
  have sub := lev.mono l.1.1.1 (below_top ed) hi
  have ne := ordinal_in_actual_rank l.1.1.1 lev (below_top ed) (ord_mem l.1.1.1 x₁)
    (sub _ (lo _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))))
  refine ⟨η,big,ed,ne,sub _ (lo _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))),?_⟩
  intro p small
  obtain ⟨h',z⟩ := lev.restrict l.1.1.1 ed
  rw [lev.agree z l.1.1.1 (below_top ed) (at_top _ _)]
  exact seedClosed.rank big z small


end IU13B2.Dyadic.InternalTree.Loom
