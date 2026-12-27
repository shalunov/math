import IntegralUniversal1636

/-! The named unrestricted binary cover on the successive product.
The actual original tails are obtained by Absorbs.tail_of_short.
The Borel property below is factorization through a named operation.
A standard Borel presentation of the tensor is a separate assertion. -/
noncomputable section
namespace IU.Model1636.Integral
open Steps Cardinal EastonGround IU1631 IU1632 IU1633 IU1633.Names IU1645 DeltaCount EastonBV
open IU.Root.Ch17.JointGroups LockedRows

variable {A : Type} [CompleteBooleanAlgebra A] {W : Name A}

def Short (A : Type) [CompleteBooleanAlgebra A] : Prop :=
  (problem A).Exact 1 ∧
  ∀ p : A, (problem A).Cover (1 : Cardinal).ord p ∧
    ∀ K : Mixed.T → Tensor A, Mixed.Chain A (Fin 2) K →
      ∃ z : Mixed.T, ∀ i, z < i → Mixed.UniversalAt (problem A) p (K i)

theorem short (C : Code (inner A)) (O : Code (outer A)) {H : SquareHost A}
    (ht : decodes H) : Short A := by
  have hlt : (1 : Cardinal.{0}).ord < theta.ord :=
    ord_lt_ord.mpr (one_lt_aleph0.trans (uncountable_lam.trans lam_lt_theta))
  refine ⟨minimum C O H ht,fun p => ?_⟩
  have hcover := (universal C O H ht p).cover
  exact ⟨hcover,fun _ hk => hk.2.2.1.tail_of_short hlt hcover⟩

def Realized (W : Name A) : Prop :=
  ∃ (r : V → RealName A) (F : Hosts.Operation A (Fin 2)) (H : SquareHost A)
      (C : Code (inner A)) (O : Code (outer A)),
    Hosts.Tables W r ∧ F.run = readRows (test W) ∧ decodes H ∧
    (∀ x, realOfColor r (H.run x) = readRows (test W) (fun i => realOfColor r (x i))) ∧
    (host C O H).Laws ⊤ ∧
    (∀ p : A, ∀ G : Tensor A, G.Laws p → G.embeds (host C O H) p) ∧
    Hosts.Factor F r ⊤ (host C O H).typed (host C O H).op ∧
    ∃ K : Mixed.T → Tensor A, Mixed.Chain A (Fin 2) K ∧
      (∀ i, Hosts.Factor F r ⊤ (K i).typed (K i).op) ∧
      ∃ z : Mixed.T, ∀ i, z < i → Mixed.UniversalAt (problem A) ⊤ (K i)

theorem from_rows {L : Hosts.Ladder} (s : Streams A) (t : Mixed.Rows L W) :
    Short A ∧ Realized W := by
  obtain ⟨⟨C⟩,⟨O⟩⟩ := rosters s
  obtain ⟨r,hr,_⟩ := t.factor
  obtain ⟨F,hF,_,H,hH,ht⟩ := hr.square
  obtain ⟨K,hK⟩ := t.tensors (Fin 2)
  have sh := short C O (H := H) ht
  exact ⟨sh,r,F,H,C,O,hr,hF,ht,hH,laws C O H,fun _ _ h => every C O H ht h,
    Hosts.tensor_factor F r _ (laws C O H),K,hK,fun i => Hosts.tensor_factor F r _ (hK.1 i),
    (sh.2 ⊤).2 K hK⟩

/-- The entire Mixed.Calculation is retained on the very same product
and W-name, including both powers and the named Fσ test. -/
theorem successive_integral (gch : GroundGCH) :
    nu = ℵ_ 1 ∧ lam = ℵ_ 2 ∧ theta = ℵ_ 3 ∧
    nu.IsRegular ∧ lam.IsRegular ∧ theta.IsRegular ∧
    Cardinal.continuum = nu ∧ lam ^ ℵ₀ = lam ∧ theta ^ lam = theta ∧
    ∃ (g : IU1635.Gates theta nu) (L : Hosts.Ladder),
      Nonempty g.Full ∧ g.Signed ∧ g.Size ∧ g.Closed ∧ g.CC ∧
      IU1635.Universal g.Full (Order.succ nu) g.host ∧
      ∃ (F : Table g.Full) (e : Roster) (W : Name (PosetRO (Pair F e))),
        Mixed.Calculation L F e W ∧ Short (PosetRO (Pair F e)) ∧ Realized W := by
  obtain ⟨a,b,c,d,f,j,l,m,n,g,L,h1,h2,h3,h4,h5,h6,F,e,W,h⟩ := Mixed.successive_mixed gch
  exact ⟨a,b,c,d,f,j,l,m,n,g,L,h1,h2,h3,h4,h5,h6,F,e,W,h,from_rows h.model.streams h.rows⟩
end IU.Model1636.Integral
