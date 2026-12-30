import B2TypeRun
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

theorem contains_issued_parameter (o : V.Ordinal δ) (X : V.obj) :
    ∃ η R, V.Ordinal η ∧ V.mem δ η ∧ levels V η R ∧ V.mem X (V.app R η) := by
  obtain ⟨η,q,R,Y,h,t,l⟩ := actual_set_has_rank (V.pair δ X)
  have v := (levels_code q).mp h
  obtain ⟨_,m⟩ := v.1
  rw [←map_at m t] at l
  have s := v.trans q (at_top _ _) _ l
  exact ⟨η,R,q,ordinal_in_actual_rank q v (at_top _ _) o
    (s _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))),v,s _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

def typeSupply (G : SharpEMDecoder V) (a : actualAlphabet V δ) (X d : V.obj) :=
  ∃ η R D H Z, V.Ordinal η ∧ V.mem δ η ∧ levels V η R ∧
    typeDiagram G δ a.H X (V.app R η) D H ∧ jointMark V δ a.H H a.ρ Z ∧
    ∀ b, V.mem b δ → ∃ κ A T, V.mem b κ ∧ V.mem κ δ ∧ V.Card κ ∧
      typeStage V δ a.H H a.ρ κ A T ∧ readsType G δ a.H X (V.app R η) D κ T ∧
      ∀ θ, V.Ordinal θ → V.mem δ θ → ∃ L P I, moveSystem a Z κ θ d L ∧
        issuerRun a d L P I ∧ a.ext.app P a.ext.empty = a.emb.j κ ∧
        stableOffers a.ext (a.emb.j L) a.F P I (a.emb.j d) ∧
        readsRun G a X (V.app R η) D Z κ θ A T P I ∧
        ∀ N γ T U, projectionWitness (levyPresentation V δ) N γ T U →
          localSigns a d L P I N γ T U ∧ (¬won V N → policySplit a d L P I γ T U)

theorem actualAlphabet.type_supply (a : actualAlphabet V δ) (w : Woodin V δ) :
    ∃ d, lengthRead V δ (V.app a.H δ) d ∧
      ∀ (G : SharpEMDecoder V) X, typeSupply G a X d := by
  obtain ⟨d,m,r⟩ := a.fresh_systems w
  refine ⟨d,m,?_⟩
  intro G X
  obtain ⟨η,R,o,e,l,x⟩ := contains_issued_parameter w.1.1.1 X
  obtain ⟨D,H,t⟩ := typeDiagram.prepare G w.1 a.levelsOk o e l x
  obtain ⟨Z,p⟩ := jointMark.make w.1 a.levelsOk t.bound a.rankMap
  refine ⟨η,R,D,H,Z,o,e,l,t,p,?_⟩
  intro b u
  obtain ⟨κ,g,k,y,s⟩ := r _ _ p.small u
  obtain ⟨T,t₀,c,_⟩ := t.local_type k
  obtain ⟨A,h⟩ := typeStage.make w.1 a.levelsOk k a.rankMap c t₀
  refine ⟨κ,A,T,g,k,y,h,t.reads k (fun c' z _ _ =>
    (c.2 _ _).trans ⟨And.right,fun v => ⟨.inr rfl,v⟩⟩),?_⟩
  intro θ v hθ
  obtain ⟨L,q⟩ := s θ v hθ
  obtain ⟨P,I,z,z₀⟩ := q.starts
  exact ⟨L,P,I,q,z,z₀,z.stable_all q,z.types q t p h,
    fun _ _ _ _ pr => ⟨z.local_signs q pr,z.policy_split q pr⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
