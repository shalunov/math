import B2CompressTotal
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



theorem compressedEdge.segment (o : V.Ordinal β) (m : V.Map j A β) (inj : V.InjOn j A)
    (t : V.power (V.succ β) = T) (r : V.Rel T T E (compressedEdge V A j β)) :
    ∃ R f, V.Map f T R ∧ Segment V T E f := by
  obtain ⟨_,_,_,h,a,ω⟩ := Fragment.universe_above V (V.pair T E)
  have l := h.transitive _ a
  have b := l _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have c := l _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨D,R,f,_,_,d⟩ := assembly (stage h ω) b c
  have tot := compressedEdge.total o m inj t r (D:=D)
    (fun _ u v => d.insert (stage h ω) b c u v)
  have e := V.laws.ext T D fun i => ⟨tot i,fun z => ((d.domain i).mp z).1⟩
  subst D
  exact ⟨_,_,d.graph,d.segment⟩

theorem compressedEdge.low (h : Inaccessible V η) (v : levels V η H)
    (t : V.mem T (V.app H η)) (m : V.Map f T R) (s' : Segment V T E f) :
    V.Map f T (V.app H η) := by
  obtain ⟨B,b⟩ := V.cut R (push T (V.env f))
    (fun s => ∃ x, V.mem x (s 1) ∧ V.atPair (s 2) x (s 0)) (by int16410)
  change ∀ i, V.mem i B ↔ V.mem i R ∧ ∃ x, V.mem x T ∧ V.atPair f x i at b
  have g : V.Map f T B := ⟨m.1,fun x a => ⟨(b _).mpr ⟨(m.2 _ a).1,_,a,(m.2 _ a).2⟩,(m.2 _ a).2⟩⟩
  have onto : V.Onto f T B := by
    intro i z
    obtain ⟨_,x,c,d⟩ := (b _).mp z
    exact ⟨_,c,map_at g d⟩
  have tr : V.isTrans B := by
    intro i z j w
    obtain ⟨_,x,c,d⟩ := (b _).mp z
    obtain ⟨y,u,_,k⟩ := ((s' _ _ c d).2 _).mp w
    exact map_at g k ▸ (g.2 _ u).1
  have low := rank_mem_of_small_transitive_onto h v (rank_member_small h v t) g onto tr
  exact fixedMapUp (v.trans h.1.1 (at_top _ _) _ low) g


end IU13B2.Dyadic.InternalTree.Loom
