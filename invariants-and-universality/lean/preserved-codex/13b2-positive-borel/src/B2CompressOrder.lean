import B2CompressRepresent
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



theorem subtreeRoster.build (V : ZFCModel.{0}) (A I K E : V.obj) :
    ∃ W, subtreeRoster V A I K E W := by
  obtain ⟨W,d,m⟩ := V.relate A I (push A (push K (V.env E))) (fun s =>
    subtreeCode V (s 2) (s 3) (s 4) (s 0) (s 1)) (by unfold subtreeCode; sets16410)
  refine ⟨W,?_,fun f h i k => m f i h k⟩
  intro z t
  obtain ⟨f,i,u,v,e⟩ := d _ t
  exact ⟨_,_,e,u,v⟩

def subtreeDown (V : ZFCModel.{0}) (F W R : V.obj) :=
  V.Rel W W R (fun p q => ShortExtenderRead V F q p false)

theorem subtreeDown.build (V : ZFCModel.{0}) (F W : V.obj) :
    ∃ R, subtreeDown V F W R := by
  exact V.relate W W (V.env F) (fun s =>
    ShortExtenderRead V (s 2) (s 1) (s 0) false)
    (by unfold ShortExtenderRead ShortBinaryTest; simp only [testAt, Bool.false_eq_true, ite_false]; int16410)

theorem subtreeQuotient.noBranch (u : subtreeQuotient V A T f I K E F W q)
    (d : subtreeDown V F W R) (br : Branch V W R b) : False :=
  excludes (R:=T) (f:=q) ⟨u.map,fun _ _ i j k =>
    (u.rule j i).mp ((d.2 _ _ i j).mp k)⟩ br

theorem subtreeQuotient.arbitraryRank (h : Inaccessible V η) (v : levels V η H)
    (k₀ : V.mem K (V.app H η)) (u : subtreeQuotient V (V.app H η) T f I K E F L q)
    (r : subtreeRoster V A I K E W) (d : subtreeDown V F W R) :
    ∃ Z p, Rank V W R Z p := by
  apply (ranking V W R).mp
  rintro ⟨b,m,a⟩
  obtain ⟨g,t,z⟩ := r.simultaneous u.classes h v k₀ m (rank_omega_mem h v)
  obtain ⟨R',d'⟩ := subtreeDown.build V F L
  apply u.noBranch d' (b:=g)
  refine ⟨t,?_⟩
  intro i l
  have j := V.laws.infinity.1.2 _ l
  exact (d'.2 _ _ (t.2 _ l).1 (t.2 _ j).1).mpr ((z _ _ j l F false).mp
    ((d.2 _ _ (m.2 _ l).1 (m.2 _ j).1).mp (a i l)))


end IU13B2.Dyadic.InternalTree.Loom
