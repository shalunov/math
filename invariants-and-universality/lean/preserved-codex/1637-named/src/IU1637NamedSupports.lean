import IU1637NamedRetention
import IU1637NamedCovers

/-! Local host support. Only the agreement with the original host on b
is required. Neither b nor the family or its enumeration is assumed to
belong to the retained algebra. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1637.Normal
open Cardinal Order Set EastonGround EastonBV EastonBV.Name IU1637Cohen IU1631 IU1632
variable {P : Type u} [Preorder P] {Q D : Set P} {ρ lam κ θ μ : Cardinal.{u}}
  {W : Words P ρ θ} {b : PosetRO P} {X M : Name (PosetRO P)} {S : Set (Word ρ θ)}

theorem interpret_basic (hQ : Complete Q) (q : Q) :
    interpret Q (condition q) = condition q.val := by
  refine le_antisymm (iSup_le fun r => (condition_le_iff _ _).mpr ?_) (interpret_at le_rfl)
  apply (lower_mem_double (principalDown P q.val) r.val.val).mpr
  intro t ht
  obtain ⟨s,hs⟩ := hQ.reduction t
  obtain ⟨x,hxs,hxt⟩ := hs s le_rfl
  obtain ⟨u,hus,hur⟩ := hQ.reflectCompat s r.val ⟨x,hxs,hxt.trans ht⟩
  have hr := (condition_le_iff _ _).mp r.property
  obtain ⟨v,hvu,hvq⟩ := (lower_mem_double (principalDown (↥Q) q) r.val).mp hr u hur
  obtain ⟨z,hzv,hzt⟩ := hs v (hvu.trans hus)
  exact ⟨z,hzt,hzv.trans hvq⟩

/-- Any larger complete subforcing reads every value of the smaller one. -/
theorem readable_mono (hD : Complete D) (hQD : Q ⊆ D) (h : Readable Q b) :
    Readable D b := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨⨆ q : {q : Q // condition q ≤ a}, condition (⟨q.val.val,hQD q.val.property⟩ : D), ?_⟩
  rw [interpret_iSup hD]
  exact iSup_congr fun _ => interpret_basic hD _

/-- For the host only the membership test at b is prescribed. The probe
map ranges over all total named ordinal maps. The same Q is enlarged. -/
structure HostOn (κ : Cardinal.{u}) (b : PosetRO P) (W : Words P ρ θ)
    (X : Name (PosetRO P)) (S : Set (Word ρ θ)) : Prop where
  small : #S ≤ κ
  host : ∃ Q : Set P, Complete Q ∧
    (∃ Xq : Name (PosetRO (↥Q)), valid κ Xq = ⊤ ∧
      ∀ k l, b ⊓ interpret Q (matrix κ Xq k l) = b ⊓ matrix κ X k l) ∧
    Split W S Q ∧
    ∀ F : Name (PosetRO P), typed (Carrier ρ) κ F = ⊤ →
      ∃ U : Set (Word ρ θ), #U ≤ ρ ∧
        ∃ D : Set P, Q ⊆ D ∧ Complete D ∧
          (∃ Fd : Name (PosetRO (↥D)), typed (Carrier ρ) κ Fd = ⊤ ∧
            ∀ (r : Carrier ρ) (l : Carrier κ),
              interpret D (labelCell Fd r l) = labelCell F r l) ∧
          Split W (S ∪ U) D

def NamedSupports (κ : Cardinal.{u}) (b : PosetRO P) (W : Words P ρ θ)
    (M : Name (PosetRO P)) : Prop :=
  ∀ X, valid κ X = ⊤ → b ≤ mem X M → ∃ S, HostOn κ b W X S

theorem host_on_iff (hv : b ≤ valid κ X) :
    HostOn κ b W X S ↔
      ∃ Y, valid κ Y = ⊤ ∧ b ≤ beq X Y ∧ NamedRetention κ W Y S := by
  constructor
  · rintro ⟨small,Q,hQ,⟨Xq,hq,hx⟩,hs,extend⟩
    let H : Table P κ := fun k l => interpret Q (matrix κ Xq k l)
    obtain ⟨Y,hy,he⟩ := matrix_code H
    refine ⟨Y,hy,matrix_ext hv (le_top.trans hy.ge) ?_,small,Q,hQ,⟨Xq,hq,?_⟩,hs,?_⟩
    · rw [he]
      exact fun k l => (hx k l).symm
    · rw [he]
      exact fun _ _ => rfl
    · intro F hf
      obtain ⟨U,hu,D,hsub,hd,hf',split⟩ := extend F hf
      refine ⟨U,hu,D,hsub,hd,(retained_matrix_iff D _).mpr ?_,hf',split⟩
      rw [he]
      exact fun k l => readable_mono hd hsub ⟨matrix κ Xq k l,rfl⟩
  · rintro ⟨Y,_,he,small,Q,hQ,⟨Xq,hq,hx⟩,hs,extend⟩
    refine ⟨small,Q,hQ,⟨Xq,hq,?_⟩,hs,?_⟩
    · intro k l
      rw [hx, matrix_congr κ he]
    · intro F hf
      obtain ⟨U,hu,D,hsub,hd,_,hf',split⟩ := extend F hf
      exact ⟨U,hu,D,hsub,hd,hf',split⟩

theorem NamedSupports.normalize (h : NamedSupports κ b W M)
    (hv : b ≤ valid κ X) (hm : b ≤ mem X M) :
    ∃ Y S, valid κ Y = ⊤ ∧ b ≤ beq X Y ∧ NamedRetention κ W Y S := by
  obtain ⟨X',hx',he⟩ := matrix_code (matrix κ X)
  have eq : b ≤ beq X X' := matrix_ext hv (le_top.trans hx'.ge) (by rw [he]; exact fun _ _ => rfl)
  obtain ⟨S,hs⟩ := h X' hx' ((le_inf eq hm).trans (mem_congr_item _ _ _))
  obtain ⟨Y,hy,hy',hr⟩ := (host_on_iff (le_top.trans hx'.ge)).mp hs
  exact ⟨Y,S,hy,(le_inf eq hy').trans (beq_trans _ _ _),hr⟩

/-- All support witnesses are fixed before the guest in coversOn.
The indexing name still reads the original family on b. -/
theorem supported_index (hp : ⊥ < b) (hf : b ≤ family κ μ M)
    (hs : NamedSupports κ b W M) :
    ∃ L, Indexing μ b M L ∧ ∃ S : Carrier μ → Set (Word ρ θ),
      ∀ i : Carrier μ, valid κ (Raw.read L i) = ⊤ ∧ NamedRetention κ W (Raw.read L i) (S i) := by
  obtain ⟨L,hL,hv⟩ := family_index hp hf
  choose Y S hy he hr using fun i => hs.normalize (hv i) (hL.member i)
  refine ⟨graph Y,hL.replace Y he,S,fun i => ?_⟩
  have eq := (graph_read Y i).ge
  have ht := valid_congr (eq.trans_eq (beq_symm _ _)) (hy i).ge
  refine ⟨top_unique ht,?_⟩
  have e : matrix κ (Raw.read (graph Y) i) = matrix κ (Y i) := by
    funext k l
    simpa only [top_inf_eq] using matrix_congr κ eq k l
  obtain ⟨small,Q,hQ,⟨Xq,hq,hx⟩,split,extend⟩ := hr i
  refine ⟨small,Q,hQ,⟨Xq,hq,by rw [e]; exact hx⟩,split,?_⟩
  intro F hf
  obtain ⟨U,hu,D,hsub,hd,⟨Xd,hv',hx'⟩,hm,sd⟩ := extend F hf
  exact ⟨U,hu,D,hsub,hd,⟨Xd,hv',by rw [e]; exact hx'⟩,hm,sd⟩

end IU1637.Normal
