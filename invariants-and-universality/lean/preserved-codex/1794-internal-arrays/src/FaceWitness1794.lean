import FaceValues1794

/-! Matching ordinal arrays to the public bank API over the full name
domain. One bank name works on the entire Boolean support of W. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Full
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

variable (I : Type u) (κ : Cardinal.{u}) (τ : Ordinal.{u})

def linkRows (W L : Name B) : B :=
  ⨅ i : τ.ToType, allNameAll (decoders B I κ) fun D =>
    (mem (pair (indexName B τ i) D) W ⇨ mem (pair (keyName B (key i)) D) L) ⊓
    (mem (pair (keyName B (key i)) D) L ⇨ mem (pair (indexName B τ i) D) W)

def linkN (G : Generic M B) (W L : Name B) :=
  ∀ i : τ.ToType, Has M i → allN G (decoders B I κ) fun D =>
    In G (pair (indexName B τ i) D) W ↔ In G (pair (keyName B (key i)) D) L

theorem linkT (W L : Name B) : Truth (linkRows I κ τ W L) (fun _ G => linkN I κ τ G W L) :=
  by
    simp only [linkN,allN,iff_iff_implies_and_implies]
    exact Truth.allS fun _ => allT _ fun _ => ((Truth.atom _).imp (Truth.atom _)).and
      ((Truth.atom _).imp (Truth.atom _))

theorem bankMaximum (W : Name B) :
    ∃ L, mem L (banks B I κ τ) ⊓ linkRows I κ τ W L =
      allNameSome (banks B I κ τ) (linkRows I κ τ W) := by
  apply Raw.maximum
  intro a b
  apply reflect
  have u := linkT I κ τ W a
  have v := linkT I κ τ W b
  unfold Truth at u v
  filter_upwards [u,v] with M ha hb G h
  rw [G.inf,G.inf,ha] at h
  rw [G.inf,hb]
  exact ⟨In.move h.2.1 h.1 (same_refl _),
    fun i hi D hd e => (h.2.2 i hi D hd e).trans
      ⟨fun p => In.move p (same_refl _) h.1,fun p => In.move p (same_refl _) (Same.symm h.1)⟩⟩

variable {I} [Nontrivial I] [Fintype I] (X : I → Type u)
include X

theorem realizeName (W : Name B) :
    ∃ L, mem W (space (lengthName B τ) (decoders B I κ)) ≤
      mem L (banks B I κ τ) ⊓ linkRows I κ τ W L := by
  obtain ⟨L,hL⟩ := bankMaximum I κ τ W
  refine ⟨L,?_⟩
  rw [hL]
  apply reflect
  have h := exT (banks B I κ τ) (linkT I κ τ W)
  unfold Truth at h
  filter_upwards [h,model (B := B) κ κ,interpretation (B := B) κ κ,domains (B := B) κ X,
    indexing (B := B) I κ τ,length (B := B) τ,own W] with M ht hm hi hd hs ho hw G hW
  let m := hi G (hm G)
  let d := hd G
  let s := hs G
  let o := ho G
  let w := m.model.founded
  let z := collapse w (value G W hw)
  have hz : SetFunction (collapse w (value G _ o.own)) (collapse w d.rules) z :=
    (collapse_function w m.model.ext m.kur _ _ _).mpr
      ((m.laws.spaceOf o.own d.frame.decoderOwn (value G _ hw)).mp hW)
  obtain ⟨V,hv,hf,e⟩ := d.to_slots s o w m.kur m.join (PSet.Equiv.refl _) z
    (inUniverse _ _) hz
  obtain ⟨l,hl,hb,ev,_⟩ := d.realize s w m.model.omega m.kur V hv hf
  refine (ht G).mpr ⟨l,hl,hb,fun i hi D hD hr => ?_⟩
  have Dv := ref m hD
  exact (edge m (ref m ((s.access.code _ o.code).2.1 (key i) (s.inKey _ hi))) Dv
    (ref m hw)).trans ((e ⟨i,hi⟩ _ ((member m Dv (ref m d.frame.decoderOwn)).mp hr)).trans
      (edge m (ref m (s.access.key _ (s.inKey i hi))) Dv ⟨hl,ev⟩).symm)

end IU1794.Extension.Internal.Full
end
