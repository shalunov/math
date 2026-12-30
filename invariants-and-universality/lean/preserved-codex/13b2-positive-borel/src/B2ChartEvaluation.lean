import B2ChartAction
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


theorem chartOn.compute (p : chartOn V f X π) (q : chartOn V f Z σ)
    (t : chartOn V f Y τ) (h : chartHull V P A T f) (w : chartFinds V A)
    (xa : V.mem X A) (ya : V.mem Y A) (za : V.mem Z A) (ja : V.mem j A)
    (ty : V.isTrans Y) (m : V.Map j X Y) (r : NominalSpan V X Y j Z) :
    chartComputation V (V.app f Z) (V.app f j) j π σ τ := by
  have e := h.map xa ya ja m
  intro x y
  constructor
  · intro l
    have y₁ := (pair_domain t.1 l).2
    obtain ⟨a,b⟩ := t.lands h (pair_domain t.1 l).1
    rw [map_at t.1 l] at a b
    obtain ⟨g,s,ga,sa,gx,v⟩ := w.reps h xa za ja m r a y₁
    have gp := (p.1.2 _ ((h.c.reflects ga xa).mpr gx)).2
    rw [p.read h ga gx xa] at gp
    refine ⟨_,_,gp,?_⟩
    rcases v with k|⟨z,u,v⟩
    · exact .inl ⟨b ▸ (h.c.graph_entry ja ga a).mpr k,k⟩
    have l₁ := h.entry m ja ga gx
    have c := (h.c.reflects sa za).mpr z
    have sp := (q.1.2 _ c).2
    rw [q.read h sa z za] at sp
    exact .inr ⟨_,_,_,_,(h.c.graph_entry ja ga l₁).mpr (m.2 _ gx).2,(m.2 _ gx).2,
      c,sp,b ▸ (h.c.graph_entry l₁ sa a).mpr u,u,v⟩
  rintro ⟨g,g',z,u⟩
  obtain ⟨g₁,g₂⟩ := pair_domain p.1 z
  obtain ⟨a,b⟩ := p.lands h g₁
  rw [map_at p.1 z] at a b
  rcases u with ⟨c,d⟩|⟨r',b',s,s',c,d,_,v,l,_,uniq⟩
  · have v := t.1.2 _ (pair_domain e c).2
    have eq := p.square t h xa ya ja m g g₁
    rw [map_at e c,map_at p.1 z,map_at m d] at eq
    exact eq ▸ v.2
  obtain ⟨sa,se⟩ := q.lands h (pair_domain q.1 v).1
  rw [map_at q.1 v] at sa se
  have old := h.entry m ja a g₂
  have eq := h.eval xa ya ja m a g₂
  rw [b,map_at e c,map_at m d] at eq
  rw [map_at m d] at old
  have x₁ := (sharp_ambient_ordered_mem_fields (h.trans ya ty)
    (h.trans ya ty _ (pair_domain e c).2 _ l)).2
  obtain ⟨xa',xe⟩ := t.lands h x₁
  have val := (h.c.graph_entry old sa xa').mp (by rwa [← eq,se,xe])
  exact (uniq _ val) ▸ (t.1.2 _ x₁).2


end IU13B2.Dyadic.InternalTree.Loom
