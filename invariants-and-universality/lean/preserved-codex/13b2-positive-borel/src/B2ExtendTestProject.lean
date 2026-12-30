import B2ExtendTestColumns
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


theorem frontBlock.sub (s : V.Map x n X) (t : V.Map y m X) (h : V.sub n m)
    (e : ∀ k, V.mem k n → V.app x k = V.app y k) : V.sub x y := by
  intro z r
  obtain ⟨k,v,rfl⟩ := s.1 _ r
  rw [e _ v]
  exact (t.2 _ (h _ v)).2

theorem frontBlock.project (h : frontBlock V U P D F) (o : V.sub n m)
    (s : codes V n X U) (t : codes V m X P) (a : V.mem i n)
    (l : IU13B1.Large.project V n X D i A) (r : IU13B1.Large.project V m X F i B) :
    frontBlock V U P A B := by
  refine ⟨fun _ w => (s _).mpr ((l _).mp w).choose_spec.2.1,
    fun _ w => (t _).mpr ((r _).mp w).choose_spec.2.1,?_⟩
  intro x y d f sub
  have dx := (s _).mp d
  have fy := (t _).mp f
  rw [l,r]
  constructor
  · rintro ⟨z,k,_,zm,e⟩
    obtain ⟨u,v,g,p⟩ := Emb.change_at (a:=i) fy (zm.2 _ a).1
    refine ⟨_,(h.2.2 _ _ ((s _).mpr zm) ((t _).mpr v) (frontBlock.sub zm v o ?_)).mp k,
      fy,v,g⟩
    intro j w
    by_cases eq : j = i
    · subst j
      exact (p (o _ a)).symm
    exact (e _ w eq).symm.trans ((frontBlock.value dx fy sub w).trans (g _ (o _ w) eq))
  rintro ⟨z,k,_,zm,e⟩
  obtain ⟨u,v,g⟩ := chartRestrict zm o (fun _ w => w)
  refine ⟨_,(h.2.2 _ _ ((s _).mpr v) ((t _).mpr zm) (frontBlock.sub v zm o g)).mpr k,
    dx,v,?_⟩
  intro j w ne
  exact (frontBlock.value dx fy sub w).trans ((e _ (o _ w) ne).trans (g _ w).symm)

end IU13B2.Dyadic.InternalTree.Loom
