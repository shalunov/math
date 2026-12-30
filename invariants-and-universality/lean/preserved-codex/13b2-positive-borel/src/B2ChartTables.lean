import B2ChartLists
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


theorem chartLists.row (h : chartLists V X) (nw : V.mem n V.omega)
    (e : chartEnum V L T E) (sub : V.sub T X) (ij : V.atPair E i j)
    (w : AttemptPrefixDomain V j n D) (d : AttemptAtomic V σ D X) : V.mem σ X := by
  have z := e.2 i (e.index _ _ ij)
  have m := z.2.1
  rw [map_at e.1.choose_spec ij] at m
  have le : V.sub n V.omega := V.omega_ord.1 _ nw
  obtain ⟨p,b,l⟩ := chartRestrict m le (fun _ g => g)
  have t := d.1.map
  have k x (xd : V.mem x D) : ∃ i, V.mem i n ∧ V.app p i = x := by
    obtain ⟨i,r,s⟩ := (w _).mp xd
    exact ⟨i,r,(l _ r).trans (map_at m s)⟩
  refine h.table nw b ?_ ?_ ?_ (fun _ _ _ u v => (map_at t u).symm.trans (map_at t v))
  · intro x a
    obtain ⟨y,yd,rfl⟩ := t.1 _ a
    obtain ⟨i,r,s⟩ := k _ yd
    have yx := sub _ (z.1 _ (b.2 _ r).1)
    rw [s] at yx
    exact h.insert.pairs h.trans h.omega _ _ yx (t.2 _ yd).1
  · intro i r
    have u : V.mem (V.app p i) D := (w _).mpr
      ⟨i,r,by rw [l _ r]; exact (m.2 _ (le _ r)).2⟩
    exact ⟨_,(t.2 _ u).2⟩
  intro x y
  obtain ⟨a,u,rfl⟩ := t.1 _ y
  obtain ⟨i,r,q⟩ := k _ u
  exact ⟨i,_,r,by rw [q]⟩

theorem chartLists.attempt (h : chartLists V X) (e : chartEnum V L T E)
    (sub : V.sub T X) (o : ActualAttemptNode V V.omega V.empty I E J π X y) :
    V.mem y X := by
  obtain ⟨n,p,g,a,rfl,rfl,nw,_,l,_,_,slots,uniq,entries,rows,_⟩ := o
  have m := l.map
  have ωx := h.trans _ h.omega
  have pair := h.insert.pairs h.trans h.omega
  have px := h.tuple nw (j := p) ⟨m.1,fun _ u => ⟨ωx _ (m.2 _ u).1,(m.2 _ u).2⟩⟩
  refine pair _ _ (ωx _ nw) (pair _ _ px (h.table nw m ?_ ?_ ?_ uniq))
  · intro x v
    obtain ⟨i,σ,rfl⟩ := entries _ v
    obtain ⟨j,D,t,u,z⟩ := rows i σ v
    exact pair _ _ (ωx _ (e.index _ _ t)) (h.row nw e sub t u z)
  · exact fun _ r => (slots _).mp ⟨_,(m.2 _ r).2⟩
  intro x v
  obtain ⟨i,σ,rfl⟩ := entries _ v
  obtain ⟨j,j₁⟩ := (slots _).mpr ⟨_,v⟩
  exact ⟨j,σ,(pair_domain m j₁).1,by rw [map_at m j₁]⟩


end IU13B2.Dyadic.InternalTree.Loom
