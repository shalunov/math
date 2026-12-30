import B2CompressSegment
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



theorem compressedEdge.fixed (o : V.Ordinal β) (r : V.Rel (V.power (V.succ β))
    (V.power (V.succ β)) E (compressedEdge V A j β))
    (g : V.Map f (V.power (V.succ β)) R) (s' : Segment V (V.power (V.succ β)) E f)
    (u : V.mem i (V.succ β)) : V.app f i = i := by
  have z := sharp_succ_ordinal o
  have on : V.sub (V.succ β) (V.power (V.succ β)) :=
    fun _ a => (V.laws.power_spec _ _).mpr (z.1 _ a)
  obtain ⟨B,b⟩ := V.cut (V.succ β) (V.env f) (fun s =>
    ¬ V.atPair (s 1) (s 0) (s 0)) (by int16410)
  change ∀ a, V.mem a B ↔ V.mem a (V.succ β) ∧ ¬V.atPair f a a at b
  by_contra k
  obtain ⟨p,w,l⟩ := V.laws.foundation _ (nonempty_set
    ((b _).mpr ⟨u,fun q => k (map_at g q)⟩))
  obtain ⟨a,n⟩ := (b _).mp w
  have id' : ∀ q, V.mem q p → V.atPair f q q := fun _ e =>
    Classical.byContradiction fun d => l _ e ((b _).mpr ⟨z.1 _ a _ e,d⟩)
  have d := (g.2 _ (on _ a)).2
  have c := (s' _ _ (on _ a) d).2
  have eq : V.app f p = p := by
    apply V.laws.ext
    intro y
    rw [c]
    constructor
    · rintro ⟨q,sq,e,fy⟩
      have qp := (compressedEdge.ordinal o a).mp ((r.2 _ _ (on _ a) sq).mp e)
      rw [← map_at g fy,map_at g (id' q qp)]
      exact qp
    intro e
    have sq := on _ (z.1 _ a _ e)
    exact ⟨_,sq,(r.2 _ _ (on _ a) sq).mpr ((compressedEdge.ordinal o a).mpr e),id' _ e⟩
  rw [eq] at d
  exact n d

def compressedValue (V : ZFCModel.{0}) (j f x : V.obj) :=
  V.app f (diagramTag V (V.app j x))

theorem compressedEdge.read (o : V.Ordinal β) (m : V.Map j A β) (inj : V.InjOn j A)
    (r : V.Rel (V.power (V.succ β)) (V.power (V.succ β)) E (compressedEdge V A j β))
    (g : V.Map f (V.power (V.succ β)) R) (s' : Segment V (V.power (V.succ β)) E f)
    (a : V.mem x A) (z : V.obj) :
    V.mem z (compressedValue V j f x) ↔ z = V.succ (V.app j x) ∨
      ∃ y, V.mem y A ∧ V.mem y x ∧ z = compressedValue V j f y := by
  have u := diagramTag.inside o (m.2 _ a).1
  have d := (s' _ _ u (g.2 _ u).2).2 z
  refine d.trans ⟨?_,?_⟩
  · rintro ⟨q,v,e,p⟩
    rw [← map_at g p]
    rcases (compressedEdge.node o m inj a).mp ((r.2 _ _ u v).mp e) with rfl|⟨y,b,l,rfl⟩
    · exact .inl (compressedEdge.fixed o r g s' (diagramTag.bound o (m.2 _ a).1))
    exact .inr ⟨_,b,l,rfl⟩
  rintro (rfl|⟨y,b,l,rfl⟩)
  · have w := diagramTag.bound o (m.2 _ a).1
    have v := (V.laws.power_spec _ _).mpr ((sharp_succ_ordinal o).1 _ w)
    have t := (g.2 _ v).2
    rw [compressedEdge.fixed o r g s' w] at t
    exact ⟨_,v,(r.2 _ _ u v).mpr ((compressedEdge.node o m inj a).mpr (.inl rfl)),t⟩
  have v := diagramTag.inside o (m.2 _ b).1
  exact ⟨_,v,(r.2 _ _ u v).mpr ((compressedEdge.node o m inj a).mpr (.inr ⟨_,b,l,rfl⟩)),(g.2 _ v).2⟩


end IU13B2.Dyadic.InternalTree.Loom
