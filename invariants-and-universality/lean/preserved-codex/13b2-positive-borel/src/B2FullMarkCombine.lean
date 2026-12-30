import B2FullMarkRead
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


theorem localMove.combineRows {g₁ s : V.obj}
    (r : localMove V δ W H κ ℓ θ R Y j A)
    (v : levels V η U) (h : Inaccessible V η) (e : A = V.app U η)
    (k : V.mem κ η) (w : V.mem D κ)
    (m : V.Map y D r.T) (a : V.Map g₁ D A) (t : V.Map s D r.I)
    (z : V.mem s r.T) (u : ∀ x, V.mem x D → readsRow V r.f y x (V.app g₁ x) (V.app s x)) :
    V.mem y r.T := by
  have ca : V.mem κ A := e.symm ▸ v.ordinals h.1.1 (at_top _ _) _ k
  have da := r.before _ ca _ w
  have ga : V.mem g₁ A := by
    have c := returnClosed.rank h v (e ▸ da) (V.pair g₁ D)
    rw [← e] at c
    exact c _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)) (fun _ l => l) _
      ((V.laws.pair_spec _ _ _).mpr (.inl rfl)) a
  have test : relativeTicket V (fun X s => ∀ b, V.mem b X → readsAll V X (s 0) (s 1) b) := by
    apply relativeTicket.each
    apply readsAll.ticket
  have read : ∀ b, V.mem b r.T → readsAll V r.T (V.app r.f D) (V.app r.f g₁) b := by
    apply ((innerEmbedding.ofFull r.step r.before r.after).read test (push D (V.env g₁))
      (by rintro (_|n); exact da; exact ga)).mp
    change ∀ b, V.mem b A → readsAll V A D g₁ b
    rw [e] at da ⊢
    exact fun _ _ => readsAll.rank h v da
  have fix := (r.jumps ca).1
  rw [fix _ w] at read
  have fact x (b : V.mem x D) :
      rowValue V (V.app r.f g₁) s x (V.app y x) ∧
      ∀ e, rowValue V (V.app r.f g₁) s x e → e = V.app y x := by
    obtain ⟨i,p,b₀,b₁,q,one⟩ := u _ b
    rw [← map_at m b₁,← map_at r.step.1 b₀] at q one
    have xk := (ord_mem h.1.1 k).1 _ w _ b
    have xx := r.before _ ca _ xk
    have jx := (graphAt_iff r.step r.before r.after ga xx (a.2 _ b).1).mpr (a.2 _ b).2
    rw [fix _ xk] at jx
    refine ⟨⟨_,jx,_,(t.2 _ b).2,q⟩,?_⟩
    rintro e' ⟨a',pair,c,si,z⟩
    rw [← map_at t si] at z
    have uniq : relativeTicket V (fun _ s => ∀ x v, V.atPair (s 0) x v →
        ∀ x' v', V.atPair (s 0) x' v' → x = x' → v = v') := by
      repeat' first | apply relativeTicket.eachEdge | apply relativeTicket.imp | apply relativeTicket.eq
    have fun₀ := ((innerEmbedding.ofFull r.step r.before r.after).read uniq (V.env g₁)
      (fun _ => ga)).mp (by
        intro x v b x' v' b' h'
        subst x'
        exact (map_at a b).symm.trans (map_at a b'))
    rw [fun₀ _ _ pair _ _ jx rfl] at z
    exact one _ z
  obtain ⟨C,_,f,fx,g,p⟩ := read _ z (fun x b => ⟨_,(m.2 _ b).1,(fact _ b).1⟩)
  have val : ∀ x, V.mem x D → V.app f x = V.app y x := by
    intro x l
    obtain ⟨a,c,d⟩ := p _ l
    exact (map_at g c).trans ((fact _ l).2 _ d)
  have eq := V.map_ext (f:=f) ⟨g.1,fun _ l => ⟨by rw [val _ l]; exact (m.2 _ l).1,(g.2 _ l).2⟩⟩ m val
  exact eq ▸ fx

end IU13B2.Dyadic.InternalTree.Loom
