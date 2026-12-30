import B2ChartIssuer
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


def chartInsert (V : ZFCModel.{0}) (X : V.obj) :=
  ∀ a, V.mem a X → ∀ b, V.mem b X → ∃ u, V.mem u X ∧
    ∀ t, V.mem t X → (V.mem t u ↔ V.mem t a ∨ t = b)

theorem chartInsert.form (V : ZFCModel.{0}) :
    Adm V (fun X _ => chartInsert V X) := by
  refine (((((Emb.member V 6 5).iff ((Emb.member V 6 3).or
    (Emb.equal V 6 4))).all 6).some 5).all 4 |>.all 3).congr ?_
  intro X s
  simp (disch := decide) only [chartInsert,Function.update_self,Function.update_of_ne]

theorem chartInsert.value (u : chartInsert V X) (t : V.isTrans X)
    (a : V.mem x X) (b : V.mem y X) : V.mem (V.adjoin x y) X := by
  obtain ⟨p,h,r⟩ := u _ a _ b
  suffices p = V.adjoin x y from this ▸ h
  apply V.laws.ext
  intro z
  rw [V.adjoin_iff]
  constructor
  · intro m
    exact (r _ (t _ h _ m)).mp m
  rintro (m|rfl)
  · exact (r _ (t _ a _ m)).mpr (.inl m)
  exact (r _ b).mpr (.inr rfl)

theorem chartInsert.pairs (u : chartInsert V X) (t : V.isTrans X)
    (w : V.mem V.omega X) : Fragment.Tuples V X := by
  have pair x y (a : V.mem x X) (b : V.mem y X) : V.mem (V.pair x y) X := by
    have z := u.value t (u.value t (t _ w _ V.laws.infinity.1.1) a) b
    have l : V.adjoin (V.adjoin V.empty x) y = V.pair x y := by
      apply V.laws.ext
      intro p
      rw [V.adjoin_iff,V.adjoin_iff,V.laws.pair_spec]
      simp only [V.laws.empty_spec,false_or]
    exact l ▸ z
  exact fun _ _ a b => pair _ _ (pair _ _ a a) (pair _ _ a b)

structure chartBase (V : ZFCModel.{0}) (X : V.obj) : Prop where
  omega : V.mem V.omega X
  small : chartSmall V X
  insert : chartInsert V X
  ranges : chartRanges V X

theorem chartBase.rank (h : Inaccessible V κ) (v : levels V κ H) :
    chartBase V (V.app H κ) := by
  have w := rank_omega_mem h v
  refine ⟨w,?_,?_,chartRanges.rank h v⟩
  · intro b c s
    by_cases l : ∃ x, V.mem x b
    · obtain ⟨j,m,o⟩ := V.onto_of_small c l
      obtain ⟨D,d,t⟩ := rank_image_closed h v w (f := j)
        ⟨m.1,fun _ z => ⟨s _ (m.2 _ z).1,(m.2 _ z).2⟩⟩
      apply rank_subset_mem v d
      intro x u
      obtain ⟨i,q,rfl⟩ := o _ u
      exact (t _).mpr ⟨i,q,(m.2 _ q).2⟩
    exact rank_subset_mem v w (fun _ z => (l ⟨_,z⟩).elim)
  intro a p b q
  exact ⟨V.adjoin a b,rank_union_mem h v (rank_pair_mem h v p (rank_pair_mem h v q q)),
    fun _ _ => V.adjoin_iff _ _ _⟩


end IU13B2.Dyadic.InternalTree.Loom
