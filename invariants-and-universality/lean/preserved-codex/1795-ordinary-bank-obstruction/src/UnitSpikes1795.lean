import RosterDiscrepancy1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {n S₀ F₀ A₀ Z₀ R₀ bank T t x₀ y₀ b a U₀ W W₀ E δ ν β h f F P₀ : S.{u}}
  {k : ℕ} {D₀ : DomainsOn V O Θ K}
variable {N₀ : Clock (segment M ℵ₀)} {code : ResultCode M V κ Rl}
  {e outer Z i test : S.{u}}
open IU1795.Ordinary.Images
variable {g d : Weight.Raw.{u}} {j : ℕ}
  {D₁ : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ)}

/-- The value graph has support exactly the singleton {x}. -/
def Spike (b x v : S.{u}) :=
  pairSet x b ∈ v ∧ ∀ z ∈ v, z.Equiv (pairSet x b)

theorem spike (N : Clock O) (c : Frame V m) (ho : O ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O) (hw : W ∈ V) (hx : x₀ ∈ W)
    (hy : Y ∈ V) (hb : b ∈ Y) (ne : ¬a.Equiv b) :
    ∃ v ∈ V, Sparse V O W Y a v ∧ Spike b x₀ v := by
  obtain ⟨s,hs,sub,fin,h⟩ := rowSupport (k := 1) N c ho down hw (fun _ => x₀) (fun _ => hx)
  have r : Relation c (fun _ y => y.Equiv b) :=
    fun _ y => y.eq (con c (c.down hy hb))
  obtain ⟨v,hv,fn,u⟩ := r.graph hs hy (fun _ _ =>
    ⟨⟨_,hb,.refl _⟩,fun _ _ _ _ l g => l.trans g.symm⟩)
  have t := (h x₀).mpr ⟨⟨0⟩,.refl _⟩
  refine ⟨v,hv,⟨s,hs,sub,fin,fn,?_⟩,(u _ t _ hb).mpr (.refl _),?_⟩
  · exact fun _ h p => ne ((u _ h _ (typed fn p).2).mp p)
  intro z hz
  obtain ⟨x,hx,y,hy,e⟩ := fn.1 _ hz
  obtain ⟨_,ex⟩ := (h _).mp hx
  exact e.trans (pairSet_congr ex ((u _ hx _ hy).mp ((PSet.Mem.congr_left e).mp hz)))

def Storage (V O W : S.{u}) :=
  ∀ Y ∈ V, ∀ a ∈ Y, ∀ b ∈ Y, ¬a.Equiv b →
    ∃ U ∈ V, (∀ v, v ∈ U ↔ v ∈ V ∧ Sparse V O W Y a v) ∧
      ∃ A ∈ V, Injection W U A ∧ ∀ x ∈ W, ∀ v ∈ U, pairSet x v ∈ A ↔ Spike b x v

theorem storage (N : Clock O) (c : Frame V m) (ho : O ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O) (hw : W ∈ V) : Storage V O W := by
  intro Y hy a ha b hb ne
  obtain ⟨U,hu,q⟩ := sparseSpace c ho hw hy ha
  have r : Relation c (Spike b) := fun x v =>
    (v.edge x (con c (c.down hy hb))).and (v.all ((var c).eq (x.wk.pair (con c (c.down hy hb)))))
  have maps : MapsTo W U (Spike b) := by
    intro x hx
    obtain ⟨v,hv,t,s⟩ := spike N c ho down hw hx hy hb ne
    refine ⟨⟨_,(q _).mpr ⟨hv,t⟩,s⟩,?_⟩
    intro w _ u _ f g
    apply PSet.Mem.ext
    exact fun z => ⟨fun h => (PSet.Mem.congr_left (f.2 z h)).mpr g.1,
      fun h => (PSet.Mem.congr_left (g.2 z h)).mpr f.1⟩
  obtain ⟨A,hA,fn,edges⟩ := r.graph hw hu maps
  refine ⟨U,hu,q,A,hA,⟨fn,?_⟩,edges⟩
  intro v hv x hx y hy tx ty
  exact (groundPair_inj (((edges _ hy _ hv).mp ty).2 _ ((edges _ hx _ hv).mp tx).1)).1

end IU1795.Ordinary.Transport
end
