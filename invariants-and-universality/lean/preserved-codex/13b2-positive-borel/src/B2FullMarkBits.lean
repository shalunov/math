import B2FullMarkStrength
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


theorem localMove.allSources (r : localMove V δ W H κ ℓ θ R Y j A)
    (v : levels V η U) (h : Inaccessible V η) (e : A = V.app U η)
    (k : V.mem κ η) (m : V.mem x r.W₀) : fixedSource r x := by
  obtain ⟨f,s,D,B,_,i,p,d,z,q⟩ := (r.edge.reps x).mp m
  have b := tuplesLow v h k (K:=r.K) (fun t => (r.edge.tuples t).mp)
  have mem : V.mem f A := by
    have c := returnClosed.rank h v b (V.pair f D)
    rw [← e] at c
    exact c _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)) p.1 _
      ((V.laws.pair_spec _ _ _).mpr (.inl rfl)) p.2.map
  exact ⟨_,_,_,_,mem,i,p,d,z,q⟩

theorem localMove.bitTest (r : localMove V δ W H κ ℓ θ R Y j A)
    (v : levels V η U) (h : Inaccessible V η) (e : A = V.app U η)
    (k : V.mem κ η) (m : V.mem y r.T) :
    ∃ s C, V.mem s r.I ∧ V.mem C (V.power r.Z) ∧
      ∀ x, V.mem x r.I → (V.atPair y x x ↔ V.atPair (V.app j C) s x) := by
  have u := r.issuer
  obtain ⟨i,t⟩ := r.raw
  obtain ⟨z,b,rfl⟩ := r.edge.onto _ m
  obtain ⟨f,s,D,fa,si,w,jy⟩ := (r.allSources v h e k b).evaluate t
  have sub := issuer_below u
  have tr := u.r.trans u.θo (at_top _ _)
  have p := tuplesLow u.v u.h u.kδ (K:=r.K) (fun z => (r.edge.tuples z).mp)
  have q := column_product u.h u.v p p r.edge.sourcePairs
  have g x (w : V.mem x r.I) := r.issue.seedIn r.before r.after r.step.1 w
  obtain ⟨C,c,a⟩ := bitFiber.code u.el tr u.ty (sub _ p) (sub _ q)
    (sub _ (rank_power_mem u.h u.v q)) r.edge.sourcePairs (tr _ (sub _ u.ax) _ fa)
    (g _ si) jy (fun _ jz => (map_at w jz).symm.trans (map_at w jy))
  have cl : seedClosed V κ A := e.symm ▸ seedClosed.rank h v k
  have ka : V.mem κ A := e.symm ▸ v.ordinals h.1.1 (at_top _ _) _ k
  have l := (r.issue.literalSpan r.before r.after r.step.1 cl).2.1
  have j₁ := u.el.map_trans u.ty (sub _ u.ax) r.before
  refine ⟨s,C,si,c,?_⟩
  intro x xi
  have e' := graphAt_iff t.el r.after j₁ m (l _ xi) (l _ xi)
  rw [t.seed ka (l _ xi) xi] at e'
  exact e'.symm.trans (a _ (g _ xi))

end IU13B2.Dyadic.InternalTree.Loom
