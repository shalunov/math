import B2ElasticAllWidths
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


theorem firstBook.otherOccurrence
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (ec : entrySymbol G c) (fc : fullSymbol G Z₂)
    (q₀ : bendSymbol G q) (args : bendArgs V Z₀ Z₂)
    (u₀ : V.sub (V.app a₀.H δ) D) (r : V.isTrans D)
    (m₀ : V.Map Z₀ V.omega (V.app a₀.H μ)) (at₀ : V.atPair Y q Z₀)
    (old : V.atPair L (V.ordered f (V.ordered μ Y)) α)
    (pr : proposedWord V D (readKit G) c m ν p k n u v N)
    (fw : V.sub f w) (tag : V.atPair K (V.ordered w m) α) :
    ∃ χ, V.mem χ δ ∧ ∃ z, V.mem z D ∧ letterRequest V D (readKit G) c m ν p k n u v N χ z ∧
      stretches V D δ V.omega μ Y Z₂ χ z := by
  have s := a₀.levelsOk
  have o := l.1.1.1
  have small := ((h.book.upper _ _ _).mp tag).2.1
  obtain ⟨ta,t⟩ := h.book.upperRow pr.tag tag
  have nd := t.1
  have ⟨e,_,hit,vals⟩ := pr.2.2.2.2.2.2
  have ar := h.arena
  have base : playBase G δ (V.ordered X w) τ W A₀ :=
    ⟨ar.rank,ar.lower,ar.woodin,t.pushed s hit,ar.inputs⟩
  obtain ⟨_,_,oa,J,j₀,sub,bend,read⟩ := h.book.readBend l.1 ar.large.matching.1 base
    fc q₀ m₀ args at₀ old
  obtain ⟨_,_,_,_,_,cells⟩ := t.values base l.1 s (ordinal_succ_native oa) (at_top _ _) ta
  have entry := t.exhibits base l.1 s ta oa ec (cells _ _ hit).2 vals hit
  obtain ⟨χ,a,cd,nc,y,_⟩ := a₀.highRank l small nd
  have split {x y} := @sharp_ambient_ordered_mem_fields V _ x y (s.trans o (below_top cd))
  have low : V.mem N (V.app a₀.H χ) := by
    rw [pr.tag] at y
    exact (split (split y).2).2
  obtain ⟨H₁,v₁⟩ := s.restrict o cd
  have d₀ := s.agree v₁ o (below_top cd) (at_top _ _)
  have d₁ := s.agree v₁ o (below_top cd) (below_top nc)
  have st := stageLevel.inLarger l.1 s cd u₀
  have col := u₀ _ (column_level s cd)
  obtain ⟨z,cell⟩ := carriedCell.make (D:=D) G a v₁ nc (d₀ ▸ low)
    (d₀ ▸ col) (d₁ ▸ u₀ _ (column_level s nd))
    (d₁ ▸ stageLevel.inLarger l.1 s nd u₀) (d₀ ▸ st)
  obtain ⟨_,_,zm,E,params,stock⟩ := cell.read l.1 s cd u₀ r
  have next := nextIn.encode base l.1 s ta oa j₀ stock (fun _ _ _ _ => Iff.rfl) entry fw t
  obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12⟩ := params
  have good := (rawNext.read (B:=V.app J (plusThree V α)) (β:=α)
    (X:=V.ordered X f) (δ:=δ) zm z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12).mpr next
  have dz := u₀ _ (rank_map_mem l.1 s (rank_omega_mem l.1 s) (column_level s cd) zm)
  exact ⟨χ,cd,z,dz,⟨pr,cell,_,col,st,y⟩,bend.allWidths read l.1 s sub zm good u₀ r⟩

end IU13B2.Dyadic.InternalTree.Loom
