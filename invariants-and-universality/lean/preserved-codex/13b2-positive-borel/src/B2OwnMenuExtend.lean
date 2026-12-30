import B2OwnMenuWidth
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


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {MM : a₀.ext.obj}

theorem menuTrack.extendLetter (t : menuTrack a₀ S₁ S₂ d Q xx yy RR PP II JJ MM)
    (sy : roundCodes G a₀.H κ c Z₂ q Z₀ G₁ W₁ Z₁)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (menu : letterMenu G a₀ c q Z₀ ρ K L j S₁ S₂) (rd : V.mem ρ δ) (kr : V.mem κ ρ)
    (s : tableState a₀ ξ B j K L yy II JJ KK LL)
    (w₀ : wordAt a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy) ii ww)
    (w₁ : wordAt a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy) (a₀.ext.succ ii) uu)
    (v₀ : a₀.ext.sub ww uu) (n₀ : a₀.ext.mem nn a₀.ext.omega)
    (b₁ : a₀.ext.mem bb (a₀.emb.j (V.succ j)))
    (r : a₀.ext.atPair LL (a₀.ext.ordered ww nn) bb)
    (e₀ : a₀.ext.mem oo a₀.ext.omega) :
    ∃ e, a₀.ext.mem e a₀.ext.omega ∧ a₀.ext.mem oo e ∧
      (∀ j, a₀.ext.mem j e → a₀.ext.mem (a₀.ext.app (a₀.emb.j d) (a₀.ext.app a₀.F j))
        (a₀.ext.app (a₀.emb.j d) (a₀.ext.app a₀.F e))) ∧
      a₀.ext.atPair KK (a₀.ext.ordered uu (a₀.ext.app a₀.F e)) bb ∧
      (∀ k, a₀.ext.mem k a₀.ext.omega → (nn = k ∨ a₀.ext.mem nn k) →
        a₀.ext.mem (a₀.ext.app (a₀.emb.j d) (a₀.ext.app a₀.F (a₀.ext.app II k)))
          (a₀.ext.app (a₀.emb.j d) (a₀.ext.app a₀.F e)) →
        a₀.ext.atPair RR (a₀.ext.app PP (a₀.ext.succ k)) (a₀.ext.app a₀.F e)) := by
  have run := t.ledger l d₀
  obtain ⟨n,w,rfl⟩ := actual_inclusion_nat a₀.emb w₀.1
  obtain ⟨p,a,rfl⟩ := actual_inclusion_nat a₀.emb n₀
  obtain ⟨β,y,rfl⟩ := (a₀.emb.members _ _).mp b₁
  obtain ⟨f,m,rfl⟩ := rank_old_map a₀.emb w w₀.2.2
  obtain ⟨_,R,_,rr,_,jr,_⟩ := run.old n₀
  obtain ⟨_,_,_,read,col⟩ := (s.down _ _ _).mp r
  rw [←jr,←a₀.emb.ordered,columnInclusion] at col
  have tb := ((h.book.reply _ _ _).mp col).2.2.2.1
  rw [←a₀.emb.succ] at w₁
  have b₂ := ((sectionLevels.read _ _ _ _).2 _ w₁.1 _).mp w₁.2.1
  obtain ⟨n',u,v,F,t₀⟩ := entryBack.make w₁.1 w₁.2.2 b₂
  have nt := a₀.emb.inj _ _ t₀.2.2.2.2.1
  subst n'
  have et := t₀.2.2.2.2.2.1
  subst uu
  obtain ⟨e,m₁,ν,N,y₁,hit,eq,tag,offer,rc⟩ :=
    sy.generate h l d₀ t₀ a e₀ rd kr y tb (fun q' => False.elim (V.laws.empty_spec n (q' ▸ at_top V n)))
  have xu := t₀.2.2.2.2.2.2.1
  have yv := t₀.2.2.2.2.2.2.2.1
  have mt := (a₀.table.1.2 _ hit.1).1
  have tg := (moveTag.lift a₀.emb).mpr offer.1
  refine ⟨e,hit.1,y₁,?_,?_,?_⟩
  · rw [hit.2.2.1]
    exact hit.2.2.2
  · apply (s.up _ _ _).mpr
    refine ⟨(a₀.emb.mem _ _).mpr (h.book.words _ _ t₀.1 t₀.2.1),mt,b₁,?_,?_⟩
    · rw [eq,←a₀.emb.ordered,columnInclusion]
      exact tag
    rw [eq]
    exact ⟨_,_,_,_,_,tg,lift_map a₀.emb t₀.2.1,yv⟩
  intro k wk nk below
  obtain ⟨r',μ,Y,h₁,e',g'⟩ := t.replyWidth h.book l d₀ n₀
  rw [← a₀.emb.inj _ _ (jr.trans h₁.symm)] at e'
  have child := yv
  rw [a₀.emb.succ] at child
  obtain ⟨before,visible,saved⟩ := run.history n₀ wk nk read w₀.2.2 child
  have above := below
  rw [hit.2.2.1] at above
  have jump := run.pass (ord_mem l.1.1.1 rc.upperWidth.1) wk nk g' above
  refine (t.rule _ _ (a₀.ext.laws.infinity.1.2 _ wk) mt).mpr ⟨?_,?_⟩
  · rw [eq] at mt ⊢
    rw [← t.chosen _ n₀] at saved
    refine ⟨_,_,_,_,_,tg,(a₀.emb.mem _ _).mpr rc.upperWidth.1,.inr
      ⟨_,_,_,_,before,visible,a₀.emb.succ n,xu,yv,(t.replies.2 _ n₀).2,(t.letters.2 _ n₀).2,saved,?_⟩⟩
    rw [←jr,←a₀.emb.ordered,columnInclusion]
    have uc : V.mem u (C V) := (V.laws.power_spec _ _).mpr
      (fun _ i => V.omega_ord.1 _ t₀.1 _ (t₀.2.2.1 _ i))
    exact (menu.later _ _ _).mpr ⟨rr,uc,(a₀.emb.mem _ _).mp mt,
      μ,Y,ν,N,p,n,v,f,F,β,e',jump,a,w,offer,(rank_subset a₀.emb).mp v₀,col,tag⟩
  intro i wi is
  obtain rfl := a₀.ext.succ_inj wk wi is
  rwa [t.chosen _ wk]

end IU13B2.Dyadic.InternalTree.Loom
