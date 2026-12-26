import MBV.TailJoin

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P J : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "I" => CardTail ρ k true
local notation "L" => ordLabel ρ.ord

/-- Keep the original Y visible. The receiving names D and injection
banks e are fixed in advance. On any valid embedding piece the actual
assigned root image v selects D (j,v). Each read and each adjacency
comparison is made in that very tuple, with no additional refinement. -/
theorem named_tail_image_read (hr : ρ.IsSingular) (l : Levels ρ)
    {α : Ordinal.{u}} (he : ℵ_ α = ρ) (hk : α.card + ℵ₀ < k) (hρ : k < ρ)
    (mt : MenuTail P ρ (α.card + ℵ₀) k) (Y : J → N) :
    ∃ D : J × V ρ → I → N, (∀ jv i, GraphAt (ordLabel (entry i).ord) ⊤ (D jv i)) ∧
    ∃ e : ∀ i t : I, entry i < entry t → V (entry t) → V (entry i) → V (entry t) → B,
    (∀ i t h, AddressBank (e i t h)) ∧
    ∀ (c : B) (U : I → N), (∀ i, GraphAt (ordLabel (entry i).ord) c (U i)) →
      ∃ X : N, CapName l X ⊤ ∧ ∃ root : V ρ,
        ∀ j (p : P), condition p ≤ c → GraphAt L (condition p) (Y j) →
        ∀ E, ValEmbeddingAt L (condition p) X (Y j) E →
        ∃ q ≤ p, ∃ v : V ρ, condition q ≤ assignedPairRead L E root (check (L v)) ∧
          ∃ g : I → N, ∀ t,
            EmbeddingAt (ordLabel (entry t).ord) (condition q) (U t) (D (j,v) t) (g t) ∧
            ∃ f : V (entry t) → V (entry t) → B, Functional f ∧
            (∀ w y, condition q ⊓ f w y =
              condition q ⊓ assignedPairRead (ordLabel (entry t).ord) (g t) w
                (check (ordLabel (entry t).ord y))) ∧
            ∀ (i : I) (h : entry i < entry t) (m : V (entry i) → V (entry t) → B),
              Functional m →
                AddressRead (condition q) (U t) (D (j,v) t) (g t) (e i t h) f m := by
  have hi := tail_size (k := k) (s := true) he
  obtain ⟨D,hD,read⟩ := named_root_image_decoder hr l entry (hi.trans_lt (hk.trans hρ))
    (fun _ => aleph0_le_aleph _) (fun i => i.property.2.1)
    (fun i => (hi.trans hk.le).trans i.property.1) Y
  have banks (i t : I) (h : entry i < entry t) :
      ∃ e : V (entry t) → V (entry i) → V (entry t) → B, AddressBank e :=
    (mt _ t.property.1 t.property.2.1 (t.property.2.2 rfl)).2.1.2
      (entry i) (hk.le.trans i.property.1) h
  choose e bank using banks
  refine ⟨D,hD,e,bank,?_⟩
  intro c U hU
  obtain ⟨X,hX,root,force⟩ := read c U hU
  refine ⟨X,hX,root,?_⟩
  intro j p hp hY E hE
  obtain ⟨q,hq,v,hv,g,hg⟩ := force j p hp hY E hE
  refine ⟨q,hq,v,hv,g,?_⟩
  intro t
  obtain ⟨f,ff,eq⟩ := (hg t).table (ordLabel_inj _)
  exact ⟨hg t,f,ff,eq,fun i h _ hm => (bank i t h).apply (hg t) ff eq hm⟩

#check named_tail_image_read
#print axioms named_tail_image_read
end MixedBV
end
