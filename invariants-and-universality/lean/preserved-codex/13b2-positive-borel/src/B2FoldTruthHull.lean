import B2FoldTruthFact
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


theorem foldInput.hull (r : foldInput V X V.omega D Z j Q k) (o : V.Ordinal k)
    (h : V.InfiniteCard k) :
    ∃ Y i π, V.isTrans Y ∧ V.Map i D Y ∧ stageCount V Y i ∧ stageCount V Y D ∧
      Elementary V Y Z π ∧ V.sub Q Y ∧ (∀ x, V.mem x Q → V.atPair π x x) ∧
      V.mem k Y ∧ V.atPair π k k ∧ foldSquare V D i j π ∧ V.AtMost Y k := by
  obtain ⟨_,td,tz,m,w,b,tq,s',l,km,u,_,f₁,f₂⟩ := r
  obtain ⟨jx,r,rx,r₁,r₂⟩ := foldCount.iff.mp w
  obtain ⟨dx,b,bx,b₁,b₂⟩ := foldCount.iff.mp b
  have c : V.AtMost Q k := ⟨u,f₁,(foldInj.iff f₁).mp f₂⟩
  obtain ⟨P,A,T,f,t,g,z⟩ := wideChart.realize h c [Z,j,D,r,b,k]
  have a := z Z (by simp)
  have d := z D (by simp)
  have v := z j (by simp)
  have p := z k (by simp)
  have inc : V.sub D A := t.c.hull.elements _ d ⟨b,b₁,b₂⟩
  obtain ⟨π,p₁⟩ := t.make a
  have e := p₁.wideElementary t a
  have im := t.map d a v m
  have ds := t.imageCount a d dx (z _ (by simp)) bx b₁ b₂
  rw [t.transitiveFixed td d inc] at ds im
  have y := t.c.transitive _ (t.c.maps.1.2 _ a).1
  have kf := t.transitiveFixed o.1 p (fun _ r => g _ (l _ r))
  have kv := (t.c.reflects p a).mpr km
  have kp := p₁.wideRead t p km a
  rw [kf] at kv kp
  have cov := t.c.contained a tq g s'
  refine ⟨_,_,_,t.trans a tz,im,t.imageCount a v jx (z _ (by simp)) rx r₁ r₂,ds,
    e,cov,?_,kv,by simpa only [kp] using (e.1.2 _ kv).2,?_,ZFCModel.trans (sub_bound y) t.c.size⟩
  · intro x q
    have l₁ := p₁.wideRead t (g _ q) (s' _ q) a
    rw [t.c.fixed tq g _ q] at l₁
    simpa only [l₁] using (e.1.2 _ (cov _ q)).2
  intro x q
  have l₁ := t.eval d a v m (inc _ q) q
  rw [t.c.fixed td inc _ q] at l₁
  refine ⟨_,(im.2 _ q).2,_,(m.2 _ q).2,?_⟩
  have l₂ := (e.1.2 _ (im.2 _ q).1).2
  have l₃ := p₁.wideRead t (t.entry m v (inc _ q) q) (m.2 _ q).1 a
  rw [l₁,l₃,← l₁] at l₂
  exact l₂

end IU13B2.Dyadic.InternalTree.Loom
