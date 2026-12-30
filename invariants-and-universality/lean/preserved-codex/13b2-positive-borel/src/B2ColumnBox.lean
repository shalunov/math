import B2TypeDiagram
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

variable {G : SharpEMDecoder V}

structure typeBox (G : SharpEMDecoder V) (δ W τ P : V.obj) : Prop where
  small : V.mem P (V.app W δ)
  cells : ∀ c z β, (V.mem β τ ∨ β = τ) → V.mem c G.C → V.Map z V.omega (V.app W β) →
    V.mem (V.ordered c z) P

theorem typeDiagram.box (t : typeDiagram G δ W X U D H) (l : V.mem τ δ) :
    ∃ P, typeBox G δ W τ P := by
  obtain ⟨Z,y⟩ := V.cartesian V.omega (V.app W τ)
  obtain ⟨P,p⟩ := V.cartesian G.C (V.power Z)
  have v := t.stages
  have a := t.large
  have m := column_product a v (rank_omega_mem a v) (column_level v l) y
  refine ⟨P,column_product a v (column_codes G a v) (rank_power_mem a v m) p,?_⟩
  intro c z β b q w
  have s : V.sub (V.app W β) (V.app W τ) := by
    rcases b with r|rfl
    · exact v.mono a.1.1 (below_top l) r
    exact fun _ u => u
  have e : V.Map z V.omega (V.app W τ) := ⟨w.1,fun _ i => ⟨s _ (w.2 _ i).1,(w.2 _ i).2⟩⟩
  exact (product_entry p _ _).mpr ⟨q,column_map y e⟩

theorem typeDiagram.local_type (t : typeDiagram G δ W X U D H) (l : V.mem κ δ) :
    ∃ T, V.mem T (V.app W δ) ∧ typeColumn V H κ T ∧
      ∀ β c z, (V.mem β κ ∨ β = κ) → V.mem c G.C → V.Map z V.omega (V.app W β) →
        (V.atPair T β (V.ordered c z) ↔ typeTrial V V.omega V.empty U D δ X β c z) := by
  obtain ⟨T,p,d⟩ := typeColumn.cut V H κ
  obtain ⟨P,q⟩ := t.box l
  obtain ⟨A,r⟩ := V.cartesian (V.succ κ) P
  have a := t.large
  have v := t.stages
  have y := column_product a v (v.ordinals a.1.1 (at_top _ _) _ (inaccessible_no_last_rank a _ l)) q.small r
  refine ⟨T,rank_subset_mem v y ?_,p,?_⟩
  · intro b u
    obtain ⟨β,x,g,rfl⟩ := d _ u
    obtain ⟨_,j,W',c,z,jd,f,k,m,⟨_,rfl,e⟩,_⟩ := (t.tape _).mp (p.1 _ u)
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    obtain ⟨_,mk⟩ := t.stages.1
    rw [←map_at mk f] at m
    exact (product_entry r _ _).mpr ⟨(V.mem_succ _ _).mpr g,q.cells c z β g k m⟩
  intro β c z r g m
  have bd := r.elim (a.1.1.1 _ l _) (fun u => u.symm ▸ l)
  exact (p.2 _ _).trans (Iff.trans ⟨And.right,fun u => ⟨r,u⟩⟩ (t.test bd g m))

end IU13B2.Dyadic.InternalTree.Loom
