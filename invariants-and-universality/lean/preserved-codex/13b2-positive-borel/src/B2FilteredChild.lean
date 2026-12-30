import B2FilteredChoice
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

theorem descentBook.filteredChild
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (p₀ : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b)
    (l : Woodin V δ) (t : responseLedger a₀ d Q RR PP II JJ)
    (s : tableState a₀ ξ B j K L yy II JJ KK LL)
    (z : tagPolicy G a₀ d c X ξ τ W A₀ j K L xx rules PP II JJ)
    (filter₀ : secondFilter a₀.ext rules PP (a₀.emb.j (V.app a₀.H δ)) yy RR)
    (s₀ : entrySymbol G c) (q : cofinalSystems a₀ d)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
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
  obtain ⟨n,w,rfl⟩ := actual_inclusion_nat a₀.emb w₀.1
  obtain ⟨p,a,rfl⟩ := actual_inclusion_nat a₀.emb n₀
  obtain ⟨β,y,rfl⟩ := (a₀.emb.members _ _).mp b₁
  obtain ⟨f,m,rfl⟩ := rank_old_map a₀.emb w w₀.2.2
  obtain ⟨_,R,_,_,_,jr,_⟩ := t.old n₀
  obtain ⟨_,_,_,read,col⟩ := (s.down _ _ _).mp r
  rw [← jr,← a₀.emb.ordered,columnInclusion] at col
  have o := ord_mem (ordinal_succ_native p₀.clock.1) y
  have tb := ((h.reply _ _ _).mp col).2.2.2.1
  rw [← a₀.emb.succ] at w₁
  have b₂ := ((sectionLevels.read _ _ _ _).2 _ w₁.1 _).mp w₁.2.1
  obtain ⟨n',u,v,F,t₀,t₁,_⟩ := p₀.nodes l.1 s₀ q o tb _ _ _ _ w₁.1 w₁.2.2 b₂
  have nt := a₀.emb.inj _ _ t₀.2.2.2.2.1
  subst n'
  have et := t₀.2.2.2.2.2.1
  subst uu
  obtain ⟨e,κ,N,y₁,hit,rc⟩ := t₀.record l s₀ d₀ t₁ p₀.1.woodin p₀.1.rank p₀.1.lower a e₀
  have k₁ := h.admit y tb (fun q' => False.elim (V.laws.empty_spec n (q' ▸ at_top V n))) t₀.1 t₀.2.1 hit rc
  have x₂ := t₀.2.2.2.2.2.2.1
  have y₂ := t₀.2.2.2.2.2.2.2.1
  refine ⟨e,hit.1,y₁,?_,?_,?_⟩
  · rw [hit.2.2.1]
    exact hit.2.2.2
  · apply (s.up _ _ _).mpr
    refine ⟨(a₀.emb.mem _ _).mpr (h.words _ _ t₀.1 t₀.2.1),(a₀.table.1.2 _ hit.1).1,b₁,?_,?_⟩
    · rw [hit.2.1,← a₀.emb.ordered,columnInclusion]
      exact k₁
    rw [hit.2.1]
    exact ⟨_,_,_,_,_,(moveTag.lift a₀.emb).mpr rfl,lift_map a₀.emb t₀.2.1,y₂⟩
  intro k wk nk below
  have mass := (a₀.table.1.2 _ hit.1).1
  refine (filter₀ _ _ (a₀.ext.laws.infinity.1.2 _ wk) mass).mpr ⟨?_,?_⟩
  · refine (z.later _ _ wk mass).mpr ⟨below,.inr ?_⟩
    obtain ⟨r',μ,Y,h₁,e',g'⟩ := z.filteredWidth filter₀ t h d₀ n₀
    rw [← a₀.emb.inj _ _ (jr.trans h₁.symm)] at e'
    have child := y₂
    rw [a₀.emb.succ] at child
    obtain ⟨before,visible,saved⟩ := t.history n₀ wk nk read w₀.2.2 child
    rw [hit.2.2.1] at below
    have jump := t.pass (ord_mem l.1.1.1 rc.upperWidth.1) wk nk g' below
    exact ⟨p,n,u,v,f,F,R,κ,μ,N,Y,β,a,before,w,visible,m,t₀.2.1,
      (rank_subset a₀.emb).mp v₀,x₂,saved,jr,e',jump,col,hit.2.1,k₁,rc⟩
  rw [hit.2.1]
  exact onTape.localRead ((moveTag.lift a₀.emb).mpr rfl) y₂


end IU13B2.Dyadic.InternalTree.Loom
